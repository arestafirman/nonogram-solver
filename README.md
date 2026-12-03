# Nonogram Solver — Make.fun `nonogram-solver-01-run-20261202`

[![Make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/arestafirman/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/arestafirman/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

Deterministic nonogram solver: one program (`main.ts`, Node 22, no
dependencies) answers all 10 instances of a set in a single run.

## How it works

- **Exact line solver (DP).** For every row and column, a forward/backward
  dynamic program over the block clues computes exactly which cells are
  forced in every consistent placement. Lines propagate to a fixed point
  through a dirty queue.
- **Probing.** Unknown cells in the most-constrained lines are tried both
  ways; a value that contradicts forces the opposite, and cells both trials
  agree on are fixed. Probing also scores branch cells.
- **Depth-first search.** Branches on the most informative cell (most
  constrained line, probing score), with chronological backtracking via a
  trail, full propagation at every node, and probing at shallow depths.
- **Deterministic budgets.** Puzzles are solved smallest-first. Every limit
  is a count of work (line solves / search nodes), never the clock, and
  there is no randomness — two runs write byte-identical outputs. If a
  puzzle's budget runs out, the fullest partial grid found is written, so
  every instance is always answered in valid format.

## Run

```sh
node main.ts   # reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt
```

## License

MIT — see [LICENSE](LICENSE).
