![](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)![](https://make.fun/badge/nonogram-solver-01-run-20261202/witty-owl-29/makefun-nonogram-solver/rank.svg)![](https://make.fun/badge/nonogram-solver-01-run-20261202/witty-owl-29/makefun-nonogram-solver/reward.svg)
[b](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver

A deterministic nonogram solver written for make.fun's Nonogram Solver bounty. It reads the ten puzzle instances from `/input/<id>/puzzle.txt` and writes a solution grid to `/output/<id>/solution.txt` for each.

## Approach

- **Exact line solver**: each row/column is solved exactly with a forward/backward dynamic program over block placements, yielding every cell forced filled or empty, plus a capped count of consistent placements.
- **Propagation**: forced cells are propagated across rows and columns to a fixpoint, with a per-line result cache.
- **Full probing**: unknown cells are tentatively set both ways and propagated; a contradiction forces the opposite value, and cells where both trials agree are merged. Candidates are ordered by placement-count tightness.
- **DFS with strong branching**: when probing stalls, the search branches on the cell whose two child probes resolve the most, evaluated with bounded look-ahead probes (maximin pick).
- **Deterministic budgets**: all work is counted in line solves, never wall-clock time, so repeated runs are byte-identical. The total budget is split across instances in three passes: a lean first pass, then concentrated budgets for unsolved instances, then leftover budget for fresh attempts.
- **SAT engine for the 60–70 tier**: puzzles with a side of 55+ go to a CDCL SAT solver (watched literals, 1-UIP learning, VSIDS, Glucose restarts, learnt-clause minimization and vivification) over an order-encoded automaton encoding of each line's block language, with level-0 probing inprocessing and lookahead probing at decision points. A short probe run orders the big puzzles and picks a search configuration per puzzle; attempts share learnt clauses under a global propagation budget.

On the practice set this solves 9 of 10 puzzles (the house line-guess baseline solves 2 of 10). Unsolved instances still produce a well-formed partial grid.

## License

MIT — see `LICENSE`.
