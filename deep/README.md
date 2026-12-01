# deep/: resume by replay over CakeML's real semantics

A fresh tree, not entangled with `hol/`, `cake/`, `cubical/` or `runtime/` above. It follows the programme in
`WHAT-WOULD-BE-DEEP.md` (kept outside the repo): make a CakeML process a live image that can be paused, moved and
resumed, with each step a theorem about upstream CakeML's own definitions. Pins: HOL4 `a9846ebe`, CakeML `ed31510b`.

Nothing in here defines its own language or machine. The objects are upstream's: `itree_semantics`, `interp`,
`machine_sem_itree`, `prune`, `compile`, `installed`, `evaluate`, `semantics_prog`.

## Layout

| Directory | Contents |
|---|---|
| `hol/base` | `itreeResidual`: residual of an interaction tree after a list of answers (`follow`), questions asked (`asked`), well-formed paths (`fits`), grafting (`splice`). |
| `hol/t1` | `resumeReplay`: T1 for Eval-free programs. Two machines, one source program, one list of FFI replies. |
| `hol/vat` | `vatProg`: the vat program as CakeML abstract syntax (journaling shim plus an event loop). `vatShim`: the shim proved against `interp`, inside an arbitrary surrounding program. |
| `hol/node` | `vatNode`: one node with a durable journal and crashes refines one sequential machine (T3, single node), on interaction trees. |
| `hol/eval` | Eval at the interaction-tree level: continuity of `evaluate` in the FFI oracle, and the tree of an Eval program built from the big-step semantics. See `hol/eval/STATUS.md`. |
| `hol/compile` | The vat program type-checked and compiled in the logic. |
| `hol/safe` | An accepted program never reaches a type error (`infers_safe_itree`); the live run and the journal replay of a vat (`vrep`); T1 for the shipped program on x64 and arm8 with only the loader assumed. |
| `hol/evalc` | The compiler theorem and T1 at the interaction-tree level for programs that use Eval. |
| `hol/space` | When out-of-memory during replay is excluded. |
| `vat-eval` | The CakeML REPL as a live image: record and replay of its FFI, kill and resume across machines. |
| `hol/host` | The one vat program: `host_prog P` hosts any translated turn function as a journalling vat (`host_prog_host_tree`). |
| `hol/display`, `hol/displayProg`, `hol/displayc` | The compositor: pure HOL, translated and hosted (`display_prog`), compiled in the logic. |
| `hol/net` | A link to `../../hol/interactionNetScript.sml`, so that `deep/` builds the display's wires without building `hol/`. |
| `hol/wstate`, `hol/wstatec` | The state worker as a resident of the host (`ws_vat_prog`), compiled and proved at machine level. See `../worker/README.md`. |
| `vat` | Build scripts (the FFI is `machine/`, Rust), and the kill-and-resume demonstration (`DEMO.md`). |
| `display` | The display's C FFI and demonstration (`README.md`). |
| `wstate` | The state worker's C FFI. |
| `screenshot` | Several vats: the specification machine, cuts, the cluster, the running three-vat board (`README.md`). |

What is left is in the root [OPEN.md](../OPEN.md), the one list (O8, O9, O19 to O26, O31 are about `deep/`). A
change counts only if it closes or narrows an item there.

## Building

On a build box with HOL4 and CakeML at the pins (`HOLDIR`, `CAKEMLDIR` set), run `Holmake` in a `hol/*`
directory. `hol/t1` needs CakeML's `compiler/backend/proofs/backend_itreeProofTheory`, which needs the whole backend
proof (hours from cold). `hol/base`, `hol/vat`, `hol/node` need only `semantics/`.
