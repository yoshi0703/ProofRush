# Run a local research study

Use this workflow after the coordinator has compared candidate questions, reviewed the original statement and prior work, and pinned the intended proposition in `Formal/Problems/<Problem>/Statement.lean`. The `lean-verification` skill covers that research and the downstream manuscript review. Commit the reviewed research inputs to the working branch before starting. Initialize the pinned Lean and Mathlib cache with `./scripts/worktree_ctl.sh init-base` if needed.

Create a plan such as the following. Names in `theorem` and `expected_type` must be fully qualified Lean identifiers. The latter names the original or separately reviewed proposition. A partial result must explicitly name its narrower proposition.

```json
{
  "problem": "SmokeTest",
  "title": "Natural-number smoke test",
  "statement": "For every natural number n, n + 0 = n and (n + 1)^2 = n^2 + 2n + 1.",
  "source": "Formal/Problems/SmokeTest/Statement.lean",
  "selection_reason": "Existing small benchmark with two independent approaches.",
  "literature": "Existing elementary identity. No novelty claim.",
  "statement_review": "Checked the universal quantifier, domain, and both conjuncts against the source.",
  "scope": "benchmark",
  "theorem": "SmokeTest.main_conjecture",
  "expected_type": "SmokeTest.SmokeStatement",
  "approaches": ["distributive expansion", "induction on n"]
}
```

Choose a fresh run ID and use it throughout. The run freezes the plan, base commit and statement. The coordinator keeps unfinished work and rationale in the run directory.

```sh
python3 scripts/research_run.py smoke init work/plan.json
python3 scripts/research_run.py smoke round codex
python3 scripts/research_run.py smoke status
```

`round claude` uses the existing Claude CLI worker. The runner prepares up to three isolated worktrees, then starts the unfinished approaches in parallel with the dispatcher timeout. A repeated `round` imports completed worker reports and skips recorded approaches. Worker failures retain stdout and workspace for inspection. If a worker process outlives an interrupted coordinator, wait for it to finish before restarting that attempt. For an approach carried out in the current session, use `prepare 1`, produce its proof and `worker_report.json` in the assigned worktree, then use `record 1`. The required report fields are `status`, `new_lemmas`, and `dead_ends`.

The status view preserves each attempted approach and its reported obstacles. Use this evidence to choose distinct approaches when starting a follow-on run. Preserve the original run and its proof candidates. A worker's report is a lead for review.

An independent reviewer checks the semantics and the exact candidate at `state/research-runs/smoke/attempt-1/Solution.lean`. Save the review outside the worker's worktree with these fields:

- `verdict` set to `accepted` after review.
- `solution_digest` containing the SHA-256 digest of the reviewed candidate.
- `notes` explaining the statement and proof checks, reviewer provenance, and any limits.

```sh
python3 scripts/research_run.py smoke verify 1 work/review.json
python3 scripts/research_run.py smoke paper work/paper.tex
```

The coordinator copies the reviewed proof alone into its verification worktree and checks it with the frozen statement, named proposition, and axiom gate. Review worker-supplied Lean before running the gate. Build the manuscript from self-contained TeX. Check the wording against the verdict, and describe remaining cases and any paper-only claims in the draft. The runner collects the manuscript, PDF, verification receipt, source files and reproducibility information under `outputs/research-runs/smoke/`. This workflow ends at a local draft.
