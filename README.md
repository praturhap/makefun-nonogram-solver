# makefun-nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/praturhap/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/praturhap/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver in a single `main.ts` (Node 22, stdlib only, no network).

Each puzzle is encoded as SAT (order-encoded block start positions per line, with cover variables) and solved by a
small CDCL solver: 2-watched literals with blockers, VSIDS, 1UIP learning, Luby restarts, periodic learnt-clause
reduction. It is fully deterministic: the only budget is a global conflict pool split over the remaining puzzles
(smallest first); the clock is never read. If a puzzle runs out of budget, the best partial grid is written.

Status: small and medium puzzles solve quickly; the largest (60+ a side) are not always solved within the budget.

Run: `node main.ts` (reads `/input/<id>/puzzle.txt`, writes `/output/<id>/solution.txt`;
`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the directories).

Bounty: https://make.fun/c/nonogram-solver-01-run-20261202
