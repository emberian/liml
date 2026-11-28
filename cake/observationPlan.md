# Observation plan worker

`cake/observationPlanWorker` checks an adaptive plan against a finite table of observations. Column zero is the least significant bit of the world mask. Each table row lists the observable ranks for one world. A plan either returns a list of ranks at a leaf or reads a column and follows the edge selected by its bit.

The process accepts one line of whitespace-separated natural numbers per call. It prints one line per result. The handshake `0` returns `42 1`. A blank output line signals malformed framing. A single `0` reports a well-framed request that the checker refused.

| Command | Payload after the command number | Successful reply |
| --- | --- | --- |
| 1 | column count, table, nodes, root, depth | `1`, number of worlds, then the leaf index and read count for each world in mask order |
| 2 | column count, table, depth, lower-bound certificate | `1` |
| 3 | column count, table, nodes, root, depth, world mask | `1`, leaf index, trace length, then each column and its observed bit |
| 4 | column count, table, present masks, nodes, root, depth | As for command 1, in present-mask order |
| 5 | column count, table, present masks, depth, lower-bound certificate | `1` |
| 6 | column count, table, present masks, nodes, root, depth, world mask | As for command 3, on a present world |

A table starts with its number of rows. Each row starts with its number of ranks. A plan starts with its number of nodes. A leaf is `0 rank-count ranks...` and a question is `1 column false-child true-child`. The root and both children are zero-based node indices. The present-mask list starts with its length and supplies masks in strictly increasing order. Lower-bound certificates use counted rows of natural numbers.

For `n` columns, every command takes a table of `2^n` rows in mask order. Commands 4–6 use the present-mask list to restrict the worlds under consideration. A lower-bound row contains a budget, an adversary answer mask and the increasing list of worlds still possible. For each informative column the mask selects a reply that keeps the remaining depth insufficient. Acceptance of bound `d` means every winning plan on those worlds needs at least `d` reads in its worst case. An accepted upper plan and lower certificate at the same depth establish optimality.

Both children of a question must precede it in the node list. At each reached leaf, the checker takes the intersection of the table rows that reach it. Its rank list must contain that whole intersection in increasing order. An empty rank list is valid only when every row reaching the leaf is empty. The reported depth must equal the maximum number of actual column reads. For an empty present-mask list, the plan consists of a single empty leaf at depth zero.

For example, the two rows below assign no ranks to world 0 and rank 7 to world 1. The plan asks column 0 at node 2 and goes to leaf 0 or 1. The first call checks the whole table. The second asks for the execution trace on world 1.

```sh
printf '%s\n' \
  '1 1 2 0 1 7 3 0 0 0 1 7 1 0 0 1 2 1' \
  '3 1 2 0 1 7 3 0 0 0 1 7 1 0 0 1 2 1 1' | cake/observationPlanWorker
```

The report is `1 2 0 1 1 1`. Both worlds use one read. The trace is `1 1 1 0 1`, recording that column 0 was true and execution reached leaf 1.

Run `python3 -m unittest cake.observationPlanChecks` to exercise the raw packet interface. The release ships the declaration list exported from `observationPlanTranslationTheory.opp_ast_def` and both CakeML v3400 target assemblies. From the repository root, `shasum -a 256 -c cake/generated/observationPlan.sha256` checks the distributed files. To reproduce both assemblies, set `CAKE_DIR` to the v3400 bootstrap directory and run `cake/observationPlanWorker --check`. The separate `--build` option links the shipped assembly for the current architecture and prints the executable path.
