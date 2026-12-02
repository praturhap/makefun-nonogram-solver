# makefun-nonogram-solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/praturhap/makefun-nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/praturhap/makefun-nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver in a single `main.ts` (Node 22, stdlib only, no network).

Each puzzle is first attacked with belief-propagation-guided decimation: every line gives exact cell marginals from a
forward/backward DP, rows and columns exchange damped messages, the most biased cells are fixed and an exact line
solver propagates the consequences. If that dead-ends, a small CDCL SAT solver (order-encoded block starts, 2-watched
literals with blockers, VSIDS, 1UIP, Luby restarts, learnt-clause reduction) finishes the job, seeded with the BP
beliefs as phases and a decreasing prefix of the decimation decisions as units. It is fully deterministic: budgets are
round and conflict counts (one global conflict pool, smallest puzzle first); the clock is never read.

Status: all 10 practice puzzles solve in about 15 s CPU; on 30 extra generated puzzles 29 solved.

Run: `node main.ts` (reads `/input/<id>/puzzle.txt`, writes `/output/<id>/solution.txt`;
`MAKEFUN_INPUT_DIR` / `MAKEFUN_OUTPUT_DIR` override the directories).

Bounty: https://make.fun/c/nonogram-solver-01-run-20261202
