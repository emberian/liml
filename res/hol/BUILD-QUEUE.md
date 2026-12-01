# Build queue for res/hol

State on 2026-12-01 (peer `meta`). Box: hbox, `/home/hbox/lanes/liml-meta/work/{res,desk}/hol`, wrapper
`~/lanes/liml-meta/hm <name> <targets>` (swarm-build 16G, `--no_prereqs`, PID file and log under `logs/`).
No job of this lane is running.

## Through HOL

| Theory | Result | What had to change in the source |
|---|---|---|
| `resBase` | built, 3 cheats (`dec_enc_num`, `dec_enc_vid`, `dec_enc_str`) | nothing |
| `resSyntax` | built (the version before `iearly`, `iwant`, `inotes`, `isolo` were added: rebuild) | nothing |
| `resText` | built | `p_ty_post` and `p_post` are their own definitions (HOL refuses a function in a mutual block that calls none of the others); `Termination fuel_tac` on `p_ty`, `p_pat`, `p_exp`; `Termination size_tac [..]` on `pp_ty`, `pp_pat`, `pp` |
| `resCodec` | built | `Termination fuel_tac` on `dec_v` |

`resTermLib` (new) holds the two termination tactics: `fuel_tac` (first argument is the fuel, in every
function of the clique) and `size_tac [i0, i1, ..]` (function k recurses on its argument ik; the measure is
`TypeBasePure.type_size` of it, closed with the `_size_def` and `_size_eq` theorems).

## Not yet through HOL, in order

| # | Step | Expect |
|---|---|---|
| 1 | `desk/hol` (ten theories; `resExt` needs `deskPrim`, and `desk/hol` needs `resBase` to `resCodec`). **Holmake refused the first attempt: "INCLUDES chain loops" between `res/hol` and `desk/hol`.** Either move `resExt` (and what follows it) to a third directory, or give `desk/hol` a copy-free include of the four built theories by building them in a directory of their own. Decide with `desk`. | desk's own queue (`desk/BUILD-QUEUE.md`) has not been started |
| 2 | `resExt`, `resCheck` | `resolve`, `unify` have `fuel_tac`. Likely to need `size_tac`: `occurs [1,1,1]`, `tvs_of [0,0,0]`, `subst_tv [1,1,1]`, `gen_ty [0,0,0]`, `has_fun [0,0,0]`, `infer_pat [2,2]`, `antis [0,0,0]`, `vcheck [2,2,2]`, `ty_of_v [1,1,1]`. `infer` still has `Termination cheat` (needs `rexp_size a < rexp_size q` for `MEM a (antis q)`). `ty_of_v` now calls `infer`, so it must come after it (it does). `unify`'s overlapping `case` rows: check the order HOL compiles |
| 3 | `resReflect` (regenerate first), `resMachine`, `resSnap`, `resKernel`, `resSim` | `pmatch [0,0]`, `splice [0,0,0]`, `fill [2,2,2]`, `patch [2,2,2]`, `refs_v [0,0,0]`, `export_v [1,1,1]` may need `size_tac`. `use_of`, `settle_k`, `cut_len`, `greet_all` are plain recursions. `image` now has 41 fields |
| 4 | T-WIDE, `resProg`, comparison of the two programs, as before | unchanged |
| 5 | Proofs. First time, I expect: `dec_enc_num/vid/str`, `rturn_stamps`, `code_holds_nothing`. At risk: everything below | |

## What the definitions now do, and what is stated about it

Implemented and running (`make -C res demo`: `typed.txt`, `authority.txt`, `branch.txt`); **none of the
theorems below is written in HOL yet**. `resProofScript.sml` is as the previous peer left it and its
statements predate these changes.

1. **Typing of live configurations.** `ty_of_v`, `frame_ty`, `strand_ty`, `live_obj` (resCheck);
   `upgrade_errs`, `fill_errs`, `image_errs` (resKernel). To state: `image_ok img ⇔ image_errs img = []`;
   preservation `image_ok img ⇒ image_ok (FST (rturn img r))` for every record; progress: no strand of an
   `image_ok` image steps to `CRaise (wrong m)`. **At risk:** (a) it rests on soundness of `infer`, which
   is algorithm W with interface width and has no declarative system written down; (b) the check is
   incomplete where a variable's static type is `value` or a wider `ref` than the value's (it can refuse a
   typed arm; it cannot accept an untyped one, if (a) holds); (c) fields declared but not yet initialised
   are not covered by `image_errs`; (d) `NEval` and the `value` type were read for holes, not proved free
   of them.
2. **Authority at enactment.** `note_use`, `use_ok`, `kern` (`admit`, `check`, `vouch`), `fgone`. To state:
   if `kern img «admit» (uses, effs)` emits any frame then every `(f, ep)` in `uses` has
   `¬fgone ∧ fepoch = ep` in `img`; `fgone` is never cleared; every message a branch accepts through an
   inherited facet is in `iused`; a branch emits no frame to a vat outside it except replies to `iopen`,
   kernel messages to doors, and views. With `wire_replaced_route_never_reappears` for the epoch half.
   **At risk:** the taint is per vat, so one stale use refuses the whole branch for ever (sound, coarse);
   in a branch of several the checks of different origins are at different moments (each precedes the
   release; revocation concurrent with enactment is not excluded, and cannot be); "no value names facet 1"
   is an invariant to prove, and `dec_v` makes references from bytes, so it holds only for frames made
   by `rturn` or the trusted world.
3. **Branches of several vats.** `cut_len`, `fork_at`, `join_branch`, `greet`, `notice`, `repoint`,
   `export_v`. To state: for painted vats the forks at `cut k`, joined, are `is_restore` of
   `(ccJ k, ccG k)` up to renaming of the forked ids, so `fork_refines` and `enact_exact` apply.
   **At risk:** frames buffered but not delivered at the cut are dropped and re-sent, which needs a
   commutation lemma; replies to questions from outside the branch leave it unheld, by design; `join` of
   forks at arbitrary moments is caught only at the level of whole messages (`ibroken`).
4. **Source machine.** Not written. The implementation was changed so that it can be a refinement: an
   open segment runs on before any message is accepted, and a segment is bounded (`seg_max` slices).
   **Found false in the design:** T6 as stated (allocation numbers are shared by the objects of a vat, so
   it holds only up to renaming); "slices are invisible" (a holder of `Ctl` sees records, pokes included,
   through `history`); "a looping object can be killed through its meta facet" (the kill waits in the
   busy object's mailbox; the bound is what ends it now).
5. **Reflection.** Not stated. Fixed in the definitions: `Ctl.same` made a reference into this vat from a
   reference into any vat; a fork stopped being a branch after its first `enact`.
