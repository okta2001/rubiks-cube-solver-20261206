# Rubik's Cube Solver

[![make.fun](https://img.shields.io/badge/make.fun-rubiks--cube--solver-orange)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)

A Rubik's Cube solver built for the make.fun
*rubiks-cube-solver-01-run-20261206* competition ($150). `main.ts` reads
every scrambled cube under the input directory (a 54-letter facelet string
in Kociemba order) and writes one short half-turn-metric solution per
instance.

## Method

Kociemba two-phase search over a cubie model with coordinate move tables
and breadth-first pruning tables:

- **Phase 1** enumerates every short route to the oriented / sliced
  subgroup and pools the candidates by their phase-2 lower bound.
- **Phase 2** is an IDA* over the slice-preserving turns with heuristic
  move ordering, an exact transposition table, and an exact depth-5 suffix
  table near the goal.
- The cube is attacked from three passes — as given, from its inverse, and
  once more under a third move order — keeping the shortest answer.

## Determinism

Every search is budgeted in expanded nodes, never in wall-clock time, so
two runs on the same input write byte-identical output. A cube that cannot
be solved inside its budget still gets an answer file, so one hard instance
never sinks the other nine.

## Practice score

**687,677** of 1,000,000 on the kit's practice set (house baseline
two-phase 1.0.0: 585,405), in about 16 seconds for all ten cubes.
