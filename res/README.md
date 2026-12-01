# Res: the resident language machine

One language for every application, tool and piece of system software of the fantasy G3; one compiled
program, `rturn : image -> record -> image # frames`, that every vat runs; programs are data inside it,
sent as messages and born at run time. Design: [design/LANGUAGE.md](../design/LANGUAGE.md),
[design/PROTOCOL.md](../design/PROTOCOL.md). This directory is that design as HOL definitions, and a
running interpreter derived from them.

**No HOL has been run on anything here.** The build boxes are off limits; `hol/*.sml` is unbuilt source.
What runs is a mechanical rendering of that source. Read "What a theorem covers" before trusting anything.

## Run it

    make -C res            # derive gen/res.cml from hol/, fetch and link the CakeML v3400 release
                           # compiler (native: arm64 macOS/Linux or x86-64), compile build/ressim
    make -C res demo       # the three recorded sessions below
    build/ressim programs/system.res listener      # then type; see run/sim.cml for the : commands

No Docker and no Python. About a minute and under 2 GB. `ressim` runs a whole system of vats in one
process (`hol/resSimScript.sml`: the specification machine with a fixed schedule). The vat program for
the real machine is `make -C res build/res.S` and `machine/link.sh machine res/build/res.S res/build/res`;
it compiles and links, and has **not** been started under the launcher (the Install frame is binary and
`g3 winject` takes text; asked of `machine`).

What the sessions show, all of it Res text sent to a running vat:

- `programs/demo.txt`: the residents of the living display (counter, keeper, clock, feed, teller, gate;
  `programs/residents.res`) loaded as text, checked, spawned as vats; the keeper upgraded in place so its
  reply type grows; the counter's strand **parked** on a `By 2` it cannot read; the checker reporting what
  the counter's upgrade owes (`event#1 is waiting and has no case for By`) and refusing the upgrade without
  it; the upgrade with the arm delivering the parked reply; every vat captured to bytes, decoded, compared
  and continued from the decoded images; attenuation by `restrict` with a tag, revocation (a later use is
  refused `Dead`); a branch holding its world-bound sends until `enact`; ill-typed requests refused before
  anything is sent; kill.
- `programs/reflect.txt`: the listener finds its own meta reference and replaces its own `say` while
  running; the reference table and the journal of a vat as values; a fork of the counter **as it was four
  records ago**, alive, edited, holding what it sends until enacted; a suspended strand read as data
  (frames as code, captured variables) and answered by hand (ill-typed answer refused); the machine's own
  definitions and the status of its theorems read from inside.
- `programs/store.txt`: a store whose files are vats of their own (contents = a function of the file's
  journal), properties through the scripting facet (`get`), and an outbox that performs an effect once.

The listener (`programs/system.res`, 60 lines of Res) is the first vat's object: a line is parsed,
checked against the types of the values the listener holds, run, shown with its type; `let x = e` keeps
it. It has no power but its references.

## How the running thing is derived

`derive/` (Rust, no dependencies) reads the `Datatype`, `Type` and `Definition` blocks of the HOL scripts
and prints each as the CakeML declaration with the same clauses in the same order
([hol/FRAGMENT.md](hol/FRAGMENT.md)); it refuses what is outside the fragment. `gen/res.cml` is its
output, committed; `make check` re-derives and compares bytes. The release CakeML compiler compiles it.

Not derived, and so a second place where meaning lives until the box build:

- `derive/prelude.cml` (60 lines): what the HOL constants `MAP`, `ALOOKUP`, `strlen`, `nsub`, ... are in
  CakeML. The translator's certificates replace it.
- `run/sim.cml`, `run/host_g3.cml`: input and output only (read a line, call `rturn`, emit).
- The 13 definitions marked PRIMITIVE in `resBaseScript.sml` (subtraction, integer division, bit
  operations), whose HOL bodies use operators outside the fragment.

## What a theorem covers

Nothing, today. Precisely:

- The statements are in `hol/resProofScript.sml` and `hol/resTextProofScript.sml` (31 of them, with three codec lemmas in resBaseScript.sml), about the
  definitions that run. Four have a proof script (`rturn_stamps`, `code_holds_nothing`, and two partial);
  none has been checked. The rest are `cheat` with a plan.
- (2026-12-01: arms, `Meta.fill` and the other holes found are now checked by the kernel, which types the
  live object, strands included; see `hol/BUILD-QUEUE.md` for what is implemented, what is stated and what
  is at risk. `resBase`, `resSyntax`, `resText`, `resCodec` have been through HOL. The lines below
  describe the statements as first written.)
- `res_safe` (type safety) **was false as stated**: the body of an `arm` was not checked
  against the frame it is attached to, and `Meta.fill` checks nothing. Both are checker work, queued.
- Several statements name predicates that are not defined yet (`quiesces`, `logical`, `adds_only`,
  `new_case`, `frame_msg`, `is_install`): they are obligations to write, and HOL would read them as
  variables. The source machine of LANGUAGE.md 6.3 (`sstep`) is not written; T1(b) and T6 wait on it.
- The base theorems (`host_prog_host_tree`, `marker_copy`, `fork_refines`, `cluster_refines`) are about
  64-byte records and byte vat ids. `rturn` uses the widened base of PROTOCOL.md section 2, which is not
  proved (T-WIDE).
- The derivation is a syntactic rendering by a tool with no proof. The CakeML compiler binary is
  upstream's bootstrapped release (its theorem, not this project's; O31).

After the box build ([hol/BUILD-QUEUE.md](hol/BUILD-QUEUE.md)): `translate` replaces the derivation,
`host_prog` replaces the host loop, and each theorem is proved or its statement corrected.

## Where the implementation departs from the design

- Constructors take zero or one argument; no record patterns; no `delegate` (a forwarder is `on _`).
- Local `let` is not generalised. Arrows carry no effect; effect levels are computed per handler
  (`query` handlers are checked not to act), calling a closure from a state field counts as acting.
- Delivery is in each sender's order for every selector (`latest`, `any` are parsed and ignored).
- No specifiers (`r @ part ...`), `make`, `delete`; no interface digests or versions; no receipts in
  the language; a reply slot carries the value only.
- A value whose parts have no single type, typed at the listener, is a `value`; `e :> ty` casts with a
  check when it runs, and anything sendable may be used where a `value` is expected.
- An object that speaks `A + B` is held at the interface `A+B`.
- `Meta.history` is `Ctl.history`/`record` for the vat, not filtered per object. `holds` reports the
  references in an object's fields, not those in its suspended strands.
- An `arm` addresses an ask in the handler's own body (labels restart in each `fun`).
- Tier 1 (`Eval`) is not started. Reclaiming is not designed.

## Files

`hol/resBase` wire numbers, association lists · `resSyntax` types, the one tree type `rexp`, values,
frames, strands, objects, facets, the image · `resText` lexer, parser, printer · `resCodec` values and
messages as bytes · `resExt` where other theories add library functions (desk's QuickDraw) · `resCheck`
the checker, `vcheck` · `resReflect` (generated) the source and theorem table · `resMachine` kernel
declarations, prims, the CEK `step` · `resSnap` the image as bytes · `resKernel` segments, sends,
facets, accept, meta, upgrade, control, history and forks, the link, `rturn` · `resSim` the system in
one process · `resProof`, `resTextProof` statements.

## Interfaces others program against

Res text; the kernel's own are in `kernel_src` (`hol/resMachineScript.sml`): `Port { cmd : str -> unit }`
(a device: the bytes after the port number of a `g3cmd`), `Ctl`, `Meta`, `Revoker`, `Resolver`, and what
every object answers (`describe`, `get`, `set`, `exists`). The first object of the first vat is created
with the port references and its vat's `Ctl`, and receives each device event as
`device (port, kind, bytes)`. Library functions are added in `hol/resExtScript.sml` (FRAGMENT.md).
