#!/usr/bin/env python3
"""Coordinate one local ProofRush study from a reviewed plan to a PDF."""
import argparse
import fcntl
import json
import re
import shutil
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from hashlib import sha256
from pathlib import Path

from state_ctl import ROOT_DIR, utc_now

MAX_APPROACHES = 3
ID = re.compile(r"[a-z][a-z0-9-]{0,39}")
DECLARATION = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def store(path, data):
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    temporary.replace(path)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run_script(script, *args, log=None):
    command = [str(ROOT_DIR / "scripts" / script), *args]
    if log is None:
        subprocess.run(command, check=True)
        return
    with log.open("w", encoding="utf-8") as output:
        subprocess.run(command, check=True, stdout=output, stderr=subprocess.STDOUT)


@contextmanager
def lock(directory):
    directory.mkdir(parents=True, exist_ok=True)
    with (directory / ".lock").open("a") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        yield


def choose_plan(path):
    plan = read_json(path)
    for key in ("problem", "theorem", "expected_type"):
        require(DECLARATION.fullmatch(plan[key]), f"Invalid declaration name: {key}")
    require("." not in plan["problem"], "Expected a single Formal problem directory name")
    for key in ("title", "statement", "source", "selection_reason", "literature", "statement_review"):
        require(isinstance(plan[key], str) and plan[key].strip(), f"Missing {key}")
    require(plan["scope"] in {"original", "partial", "benchmark"}, "Unknown result scope")
    approaches = plan["approaches"]
    require(1 <= len(approaches) <= MAX_APPROACHES, "Specify one to three distinct approaches")
    require(all(isinstance(item, str) and item.strip() for item in approaches), "Invalid approach")
    require(len(set(approaches)) == len(approaches), "Remove duplicate approaches")
    return plan


class Study:
    def __init__(self, run_id):
        require(ID.fullmatch(run_id), "Invalid run ID")
        self.run_id = run_id
        self.directory = ROOT_DIR / "state" / "research-runs" / run_id
        self.plan_path = self.directory / "plan.json"

    def init(self, path):
        plan = choose_plan(path)
        plan["statement_digest"] = digest(self.baseline("Statement.lean", plan))
        plan["base_commit"] = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT_DIR, text=True).strip()
        if self.plan_path.exists():
            require(plan == self.plan, "This run already has a different plan or baseline")
            return
        subprocess.run(
            ["git", "diff", "--exit-code", "HEAD", "--", f"Formal/Problems/{plan['problem']}/Statement.lean",
             "Formal/lean-toolchain", "Formal/lakefile.toml", "Formal/lake-manifest.json"],
            cwd=ROOT_DIR, check=True,
        )
        store(self.plan_path, plan)

    @property
    def plan(self):
        return read_json(self.plan_path)

    def baseline(self, filename, plan=None):
        plan = self.plan if plan is None else plan
        return ROOT_DIR / "Formal" / "Problems" / plan["problem"] / filename

    def check_baseline(self, tree):
        head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=tree, text=True).strip()
        require(head == self.plan["base_commit"], f"Checkout does not match the recorded base commit: {tree}")
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "Formal"], cwd=ROOT_DIR, check=True)
        require(digest(self.baseline("Statement.lean")) == self.plan["statement_digest"], "Baseline statement changed")

    def attempt(self, index):
        require(1 <= index <= len(self.plan["approaches"]), "Unknown approach number")
        return self.directory / f"attempt-{index}"

    def worktree(self, index):
        return ROOT_DIR / "worktrees" / f"study-{self.run_id}-{index}"

    def prepare(self, index):
        plan = self.plan
        attempt = self.attempt(index)
        tree = self.worktree(index)
        require(digest(self.baseline("Statement.lean")) == plan["statement_digest"], "Baseline statement changed")
        attempt.mkdir(exist_ok=True)
        if not tree.exists():
            self.check_baseline(ROOT_DIR)
            run_script("worktree_ctl.sh", "create", tree.name, plan["problem"])
        self.check_baseline(tree)
        assignment = tree / "research_assignment.md"
        if not assignment.exists():
            assignment.write_text(
                f"Research approach: {plan['approaches'][index - 1]}\n"
                f"Target theorem: {plan['theorem']} : {plan['expected_type']}\n"
                f"Source: {plan['source']}\n"
                "Write the proposed solution and worker_report.json in this worktree. Record"
                " concrete obstacles. Keep the work local and don't change shared state.\n",
                encoding="utf-8",
            )
        return tree

    def record(self, index):
        attempt = self.attempt(index)
        tree = self.worktree(index)
        require(not (attempt / "result.json").exists(), "Approach already recorded")
        self.check_baseline(tree)
        report = read_json(tree / "worker_report.json")
        require(report["status"] in {"solved", "counterexample_found", "partial_lemma", "stalled"},
                "Unknown worker report status")
        for key in ("new_lemmas", "dead_ends"):
            require(isinstance(report[key], list) and all(isinstance(x, str) for x in report[key]),
                    f"Worker report must contain a string list for {key}")
        record = {"approach": self.plan["approaches"][index - 1], "report": report, "recorded_at": utc_now()}
        solution = tree / "Formal" / "Problems" / self.plan["problem"] / "Solution.lean"
        if report["status"] in {"solved", "counterexample_found"}:
            candidate = attempt / "Solution.lean"
            candidate.write_bytes(solution.read_bytes())
            record["solution_digest"] = digest(candidate)
        store(attempt / "result.json", record)

    def dispatch(self, engine):
        pending = []
        for index in range(1, len(self.plan["approaches"]) + 1):
            attempt = self.attempt(index)
            if (attempt / "result.json").exists():
                continue
            tree = self.prepare(index)
            if (tree / "worker_report.json").exists():
                self.record(index)
            else:
                previous_log = tree / "worker_stdout.log"
                if previous_log.exists():
                    with (
                        tempfile.NamedTemporaryFile(dir=attempt, prefix="worker-", suffix=".log",
                                                    delete=False) as archived,
                        previous_log.open("rb") as original,
                    ):
                        shutil.copyfileobj(original, archived)
                pending.append((index, tree))
        # Preparation is serial because the legacy helper also records the statement lock.
        with ThreadPoolExecutor(max_workers=MAX_APPROACHES) as executor:
            tasks = [(index, executor.submit(run_script, "dispatch_worker.sh", engine,
                       tree.name, self.plan["problem"], "prover", "--foreground")) for index, tree in pending]
            failures = []
            for index, task in tasks:
                try:
                    task.result()
                    self.record(index)
                except (OSError, ValueError, KeyError, subprocess.SubprocessError) as error:
                    failures.append(f"approach {index}: {error}")
            require(not failures, "; ".join(failures))

    def verify(self, index, review_path):
        plan = self.plan
        evidence = self.directory / "verified.json"
        require(not evidence.exists(), "This run already has a verified candidate")
        self.check_baseline(ROOT_DIR)
        attempt = self.attempt(index)
        candidate = attempt / "Solution.lean"
        result = read_json(attempt / "result.json")
        review = read_json(review_path)
        require(result.get("solution_digest") == digest(candidate), "Candidate changed after recording")
        require(review.get("verdict") == "accepted" and review.get("solution_digest") == digest(candidate),
                "An independent accepted review of this exact candidate is required")
        require(isinstance(review.get("notes"), str) and review["notes"].strip(), "Review notes are required")
        require(digest(self.baseline("Statement.lean")) == plan["statement_digest"], "Baseline statement changed")
        tree = ROOT_DIR / "worktrees" / f"study-{self.run_id}-verify"
        if not tree.exists():
            run_script("worktree_ctl.sh", "create", tree.name, plan["problem"])
        self.check_baseline(tree)
        # Integrate only the reviewed proof into the coordinator's own verification tree.
        relative_target = f"Formal/Problems/{plan['problem']}/Solution.lean"
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--", "Formal", f":(exclude){relative_target}"],
                       cwd=tree, check=True)
        target = tree / "Formal" / "Problems" / plan["problem"]
        unexpected = subprocess.check_output(
            ["git", "ls-files", "--others", "--exclude-standard", "--", "Formal"], cwd=tree, text=True)
        require(not unexpected, "Unexpected input in the verification tree")
        require(digest(target / "Statement.lean") == plan["statement_digest"], "Verification statement changed")
        (target / "Solution.lean").write_bytes(candidate.read_bytes())
        run_script("verify_gate.sh", tree.name, plan["problem"], plan["theorem"], plan["expected_type"],
                   log=self.directory / "lean.log")
        store(evidence, {"attempt": index, "verified_at": utc_now(), "theorem": plan["theorem"],
                         "expected_type": plan["expected_type"], "scope": plan["scope"],
                         "statement_digest": plan["statement_digest"], "solution_digest": digest(candidate),
                         "lean_log_digest": digest(self.directory / "lean.log"), "review": review})

    def paper(self, source):
        self.check_baseline(ROOT_DIR)
        evidence = read_json(self.directory / "verified.json")
        candidate = self.attempt(evidence["attempt"]) / "Solution.lean"
        require(digest(candidate) == evidence["solution_digest"], "Verified proof changed")
        require(digest(self.baseline("Statement.lean")) == evidence["statement_digest"], "Verified statement changed")
        require(digest(self.directory / "lean.log") == evidence["lean_log_digest"], "Verification log changed")
        deliverables = ROOT_DIR / "outputs" / "research-runs" / self.run_id
        deliverables.parent.mkdir(parents=True, exist_ok=True)
        require(not deliverables.exists(), f"Output already exists: {deliverables}")
        with tempfile.TemporaryDirectory(dir=deliverables.parent) as temporary:
            staging = Path(temporary) / "paper"
            staging.mkdir()
            manuscript = staging / "paper.tex"
            manuscript.write_bytes(source.read_bytes())
            with (self.directory / "paper-build.log").open("w", encoding="utf-8") as output:
                subprocess.run(["tectonic", "--untrusted", "--outdir", str(staging), str(manuscript)],
                               cwd=staging, check=True, stdout=output, stderr=subprocess.STDOUT)
            pdf = staging / "paper.pdf"
            require(pdf.read_bytes().startswith(b"%PDF-"), "No PDF produced")
            for filename, path in {"Statement.lean": self.baseline("Statement.lean"), "Solution.lean": candidate,
                                   "lean.log": self.directory / "lean.log", "verified.json": self.directory / "verified.json",
                                   "plan.json": self.plan_path}.items():
                (staging / filename).write_bytes(path.read_bytes())
            store(staging / "paper-build.json", {"source_digest": digest(manuscript), "pdf_digest": digest(pdf),
                                                 "built_at": utc_now(), "publication": "local"})
            for filename in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
                pinned = ROOT_DIR / "Formal" / filename
                if pinned.is_file():
                    (staging / filename).write_bytes(pinned.read_bytes())
            (staging / "REPRODUCE.md").write_text(
                "# Reproduce this draft\n\n"
                "Use the pinned Lean toolchain and the included Lake configuration. In a fresh copy, "
                "place Statement.lean and Solution.lean under Problems/<problem>/ alongside lakefile.toml. "
                "Read problem, theorem and expected_type in plan.json. Fetch the Mathlib cache if required, then "
                "run `lake build Problems.<problem>.Solution`. Create Audit.lean importing "
                "`Problems.<problem>.Solution`, with `example : <expected_type> := <theorem>` and "
                "`#print axioms <theorem>` on separate lines. Run `lake env lean Audit.lean`. "
                "Compare the output with lean.log.\n\n"
                "Build the manuscript with `tectonic --untrusted paper.tex`. "
                "The status in paper-build.json describes the local build.\n",
                encoding="utf-8",
            )
            staging.rename(deliverables)
        print(deliverables)

    def status(self):
        attempts = []
        for index, approach in enumerate(self.plan["approaches"], start=1):
            attempt = self.attempt(index)
            result = attempt / "result.json"
            outcome = read_json(result).get("report") if result.exists() else None
            attempts.append({"index": index, "approach": approach, "report": outcome,
                             "prepared": self.worktree(index).exists()})
        output = ROOT_DIR / "outputs" / "research-runs" / self.run_id
        print(json.dumps({"plan": str(self.plan_path), "attempts": attempts,
                          "verified": (self.directory / "verified.json").exists(),
                          "local_output": str(output) if output.exists() else None}, indent=2, ensure_ascii=False))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run_id")
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("init").add_argument("plan", type=Path)
    commands.add_parser("prepare").add_argument("index", type=int)
    commands.add_parser("record").add_argument("index", type=int)
    commands.add_parser("round").add_argument("engine", choices=["codex", "claude"])
    verify = commands.add_parser("verify")
    verify.add_argument("index", type=int)
    verify.add_argument("review", type=Path)
    commands.add_parser("paper").add_argument("source", type=Path)
    commands.add_parser("status")
    args = parser.parse_args()
    try:
        study = Study(args.run_id)
        with lock(study.directory):
            if args.command == "init":
                study.init(args.plan)
            elif args.command == "prepare":
                print(study.prepare(args.index))
            elif args.command == "record":
                study.record(args.index)
            elif args.command == "round":
                study.dispatch(args.engine)
            elif args.command == "verify":
                study.verify(args.index, args.review)
            elif args.command == "paper":
                study.paper(args.source)
            else:
                study.status()
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
