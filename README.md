# Nonogram solver — make.fun nonogram-solver-01

A single-file, dependency-free nonogram solver (`main.ts`, plain JavaScript
syntax so it runs under Node 22 type-stripping as `node main.ts`).

## How it works

1. **Exact line solving.** Each row/column is solved exactly with a
   forward/backward dynamic program: the cells every valid placement of the
   clue agrees on are written, and a line with no valid placement is a
   contradiction. Propagation runs to a fixed point with dirty row/column
   tracking (only lines that changed are re-solved).
2. **Depth-first search.** Branches on the first unknown cell of the
   shortest line, FILLED first, with incremental dirty propagation.
   This alone finishes the small puzzles (15–30 a side) in ~100 nodes.
3. **Probing (mediums, 33–55 a side).** Every unknown cell is tried both
   ways at the root: a value that contradicts is ruled out (the other value,
   with its propagation, is kept) and cells both trials agree on are set,
   repeating until a full pass moves nothing. On probe-friendly mediums this
   leaves ~25 unknowns, which the DFS then finishes in a handful of nodes.
   Budgeted by line solves (100,000).
4. **Min-conflicts over row placements (unsolved mediums only).** State is
   one valid placement per row, so rows always satisfy their clue; the
   energy is the sum over columns of the min Hamming distance to the column
   clue (computed with per-column min-cost tables, so a move's exact delta
   costs O(changed cells × blocks)). Moves shift one block by one cell or
   sample a fresh placement; greedy with a 10% random walk. Fixed-seed
   PRNG, fixed 100,000-step budget.
5. **Large puzzles (56+ a side)** get only a small bounded DFS attempt:
   probing was measured to determine well under 1% of cells on every draw
   of this tier (three sets checked), and local search stalls far from zero,
   so no work is wasted there.

Puzzles are solved smallest-first so quick wins are banked before work is
spent on the big ones. Every puzzle always gets a valid-format answer
(unsolved ones write the line-solved partial grid with unknown cells as
`.`), so the entry always passes the "answered" gate.

All budgets are counted in work (line solves / search nodes / local-search
steps), never in wall-clock time. There are no clock reads, no randomness
(the only PRNG is fixed-seed), no network, and no reads outside the input
directory — so two executions write byte-identical outputs.

## Measured results (local, Node 24; grader uses Node 22)

| Set | Score | Solved |
| --- | --- | --- |
| Practice (kit) | **600,000** | i001–i006 (6/10) |
| Fresh draw, seed `1111…` | **500,000** | i001–i004 + i006 (5/10) |
| Fresh draw, seed `2222…` | **500,000** | i001–i004 + i005 (5/10) |

House baseline (line-guess 1.0.0) scores 200,000 on the practice set.
Runtime is ~7 s on the practice set and ~12 s on the fresh draws
(the extra time is the min-conflicts ticket on the unsolved medium);
well inside the 60 s wall budget.

The 60–70 tier is the known gap: line solving leaves ~99% of cells
unknown, single-cell probing determines <1% of cells, plain DFS needs
>500k nodes without solving, and local search stalls at energy ≈300
(≈124–158 on the 40–50 tier). No method tested here solves them within
budget, so they are answered with valid partial grids.

## Run / score locally

```sh
# practice set
MAKEFUN_INPUT_DIR=kit/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
MAKEFUN_OUTPUT_DIR=out MAKEFUN_REFERENCE_DIR=kit/practice/reference \
  MAKEFUN_SCORES_DIR=scores node kit/program/scorer/score.ts

# determinism check
MAKEFUN_INPUT_DIR=kit/practice/input MAKEFUN_OUTPUT_DIR=out2 node main.ts
diff -r out out2   # must be empty
```

## License

MIT (see LICENSE).
