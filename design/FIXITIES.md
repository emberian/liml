# What is fixed in the tree that should be general

A companion to [G3.md](G3.md). Each row was checked against the file at the line given (tree at commit
`3024ccc`, 30 November 2026). "Replaces it" names the general thing and the section of G3.md that specifies
it. The order is by how much each one blocks a real application, worst first.

The machinery these sit in is real: the host construction (`host_prog_host_tree`), the cluster refinement,
cuts taken while running, fork and enact, code replaced by `Eval`. The fixities are in what that machinery
was instantiated at, and in a few places in the machinery's own types.

## A. The population and the cast

| # | Fixed | Where | Replaces it |
|---|---|---|---|
| A1 | One turn function for every vat, dispatching on a role number; a new kind of resident is an edit to this function and a recompile in the logic for both instruction sets. | `deep/hol/living/livingScript.sml:517-531` (`lturn`), `:420-477` (`rturn`, one `case` arm per resident kind) | The universal resident: one compiled program that runs code it is sent (G3.md S2). |
| A2 | The cast is a closed datatype of eight constructors: clock, counter, feed, field, switch, teller, gate, none. | `livingScript.sml:372-382` (`rbody`), `:479-490` (`rinit` maps role 2..8 to a constructor), `:510` (`2 ≤ role ≤ 8`) | Residents are values of the resident language; the set is open (S2). |
| A3 | The population is nine processes named in a shell variable; the launcher is a shell script; nothing is born or dies at run time. | `deep/living/living.sh:21` (`VATS="1 2 3 4 5 6 7 8 9"`), `:39-50` (roles injected by hand, in a required order) | Spawn: the first message to an unborn vat carries its code; a launcher that is transport (S1). |
| A4 | The specification machine's vats are indexed by a byte, and the outside world is the one address 255. | `deep/screenshot/hol/sys/vatSysScript.sml:130` (`pos : word8 -> 'r vtree`), `:34` (`usr = 255w`), `:138`; `deep/screenshot/board/board_ffi.c:239` (`VAT_ID must be 1..253`) | References `(vat, facet, epoch)` with vat identifiers that are spawn paths of unbounded numbers; many world endpoints, each a device or boundary resident (S1, S6). |
| A5 | Any vat may address any vat: the destination is the first byte of the message and nothing checks that the sender was given it. Grants and epochs exist only for surfaces, inside the compositor's board. | `vatSysScript.sml:38-40` (`dest`), `livingScript.sml:54-56` (`lmsg`), `:440` (the feed addresses vat `t` by number) | References are held only by being given; confinement is a theorem of the runtime (S1, T-CONFINE). |
| A6 | The screen layout, the wiring and the labels are constants of the compiled program. | `livingScript.sml:322-333` (`geoms0`), `:336-338` (`wired`), `:282-317` (labels) | Surfaces are created, moved and destroyed by requests; the layout is the window manager's state (S4). |

## B. Messages, records and counters

| # | Fixed | Where | Replaces it |
|---|---|---|---|
| B1 | A record is 64 bytes; a message carries 60 bytes of payload; longer things are cut by hand (source code is sent in 56-byte pieces). | `deep/hol/node/vatNodeScript.sml:141` (`rec_ok`), `deep/hol/host/vatHostProgScript.sml:9` (`CopyAw8Str buf 0 64`), `vatSysScript.sml:44-49` (`rec_of`: `TAKE 60`), `board_ffi.c:53-54`, `deep/living/eval/vat_boot.cml:58-61` | Records of any length with a length header; a value is one message (S1). |
| B2 | Message kinds are a table of small numbers in a comment, and each handler tests `kind = n ∧ snd = m` on untyped byte lists. Worker requests are lists of numbers with positional meaning. | `livingScript.sml:23-34` (the table), `:261-270` (`cturn`), `:242` (`[2; p; 0; i; e; b; ...]`), `hol/liveStateScript.sml:25-30` | One typed protocol: `(target, verb, argument, reply slot)` with interfaces as data (S3; the definition is `lang`'s PROTOCOL.md). |
| B3 | Epochs, cut colours and message indices are bytes or two bytes: after 255 rebindings a surface refuses every update, 255 captures exhaust the colours, a vat can send 65,536 messages in its life, the view cursor wraps at 2^24. | `livingScript.sml:50-52` (`cbyte = MIN cc 255`), `:233-235` (`cur_of`, three bytes), `:416`; `deep/hol/livingProg/livingShotScript.sml:188,207` (`k < 256`); `board_ffi.c:55` (`MAXIDX 65536`), `:74-75`; `deep/living/living_tool.c:154` | Unbounded numbers in the model and a variable-length encoding on the wire (S1). The theorems do not use the bounds except to state them. |
| B4 | A request and its reply are two unrelated messages; "pending" is a field a resident keeps by hand. | `deep/hol/upgrade/residentsScript.sml:345` (`counter_obligation` is about `s.wait = SOME (q,k)`) | Reply slots in the protocol, so that pending requests are visible to fork, upgrade and capture uniformly (S3). |

## C. The display and input

| # | Fixed | Where | Replaces it |
|---|---|---|---|
| C1 | The screen is 80 by 24 character cells; a pixel is a glyph byte and a colour attribute. | `livingScript.sml:365-366` (`cinit`), `deep/hol/living/livingFrameScript.sml:281` (`compose 80 24`), `deep/hol/display/displayScript.sml:40-42` | Pixels: the frame type is a parameter; surfaces hold display lists or pixel buffers (S4). |
| C2 | A view update is at most 50 bytes, in effect one row of text; a text field holds 30 characters. | `livingScript.sml:414` (`TAKE 50 (rvalue body)`), `:448` (`LENGTH txt < 30`) | Follows from B1 and C1. |
| C3 | The only output device is a terminal, addressed by escape sequences built in the model; the only input device is that terminal's bytes, parsed in the compositor. | `displayScript.sml:481-486` (`render_op`), `:517-545` (`mouse`, `tty_feed`), `livingScript.sml:263-266` | Devices are residents: framebuffer, pointer, keyboard, clock, sound, network, store (S6). The compositor consumes typed events and emits spans. |
| C4 | Window-management policy is inside the compositor: right-drag moves, a press focuses, particular control characters revoke, grant and raise. | `livingScript.sml:171-214` (`lhandle`: `b = 2` drags, `k = 7`, `k = 18`, `k = 20`) | The compositor keeps mechanism (compose, hit-test, route, epochs); the window manager is an ordinary resident holding the root surface (S4). |
| C5 | Four event kinds: press, release, motion, key. No drag between surfaces, no keyboard focus as something held, no text input beyond one byte per key. | `displayScript.sml:502-507` | The `View` interface (S3, S4). |
| C6 | Surfaces are a flat list, top first; no tree, no regions other than rectangles with transparent cells. | `livingScript.sml:98-106` (`geoms : geom list`), `:60-63` | A surface tree with regions (S4). |
| C7 | The compositor is addressed as vat 1 and treats peer 1 as "myself". | `livingScript.sml:155` (`r = 1`), `:416` (updates go to `lmsg cc 1 2`), `:429` (`snd = 1`) | A view is given a reference to its surface; nobody knows the compositor's number (S1). |

## D. Theorems stated per resident

| # | Fixed | Where | Replaces it |
|---|---|---|---|
| D1 | Holding effects until enactment is a resident role (the gate), and the theorem is about that role. | `livingScript.sml:464-475`; `deep/hol/livingfork/livingForkScript.sml:115` (`living_gate_world`), `:149` | Holding world-addressed sends is the runtime's, so the theorem is about every resident (T-HOLD). |
| D2 | The upgrade obligation is proved for one counter. | `deep/hol/upgrade/residentsScript.sml:345` (`counter_obligation`); the general lemma `position_free_iff` is at `upgradeScript.sml:181` | The obligation is generated per handler by the checker that runs in the vat (T-UPGRADE; O11). |
| D3 | The colour discipline is discharged for `lturn`. The general lemma exists (`host_painted`: any turn function keeping the discipline). | `deep/hol/livingProg/livingShotScript.sml:207` (`living_painted`) | Stamping is done by the runtime; one instance covers every resident (T-PAINT). |
| D4 | The frame, press and revocation theorems are about the one compiled layout. | `livingFrameScript.sml:279` (`living_frame`), `:486` (`living_press`) | The same statements over any reachable surface tree (T-FRAME, T-PRESS). |

## E. Code at run time

| # | Fixed | Where | Replaces it |
|---|---|---|---|
| E1 | Code compiled inside a running vat needs x86-64 Linux: CakeML supports `Eval` on x64 only. A capture of such a vat cannot be continued on arm64. | `deep/living/eval/build.sh:9` | An interpreter of the resident language compiled for both instruction sets; `Eval` as an optimisation behind an equivalence theorem (S2). |
| E2 | The bytes of the `Eval` vat are the CakeML release's; no theorem names them (O31), and nothing new is proved of that vat. | `deep/living/eval/build.sh:13`, `deep/living/eval/README.md` | As E1; O31 leaves the critical path. |
| E3 | The `Eval` vat reimplements the vat discipline in source: its own journalling loop, its own colour stamping, a counter written against mutable refs. | `deep/living/eval/vat_boot.cml:36-68`, `:74-107` | One runtime (S2); the rule "one vat, one protocol" (FLOW) restored. |
| E4 | A resident's state must be rebuilt by replaying its whole journal; spool files are never removed. | `deep/living/README.md:156`; O8 | Derived dump and load for first-order resident state; compaction of journal and spool below a snapshot (T-SNAP). O8 remains for closures. |
| E5 | The heap and stack sizes are fixed when the process starts. | `board_ffi.c:246-250` | Not replaced by this design; stated as a limit (G3.md, "What is not matched"). |

## F. Trusted code that decides

| # | Fixed | Where | Replaces it |
|---|---|---|---|
| F1 | The cut of a capture is computed by C from the files. | `deep/living/living_tool.c:144-241` | The cut function in CakeML, run by a capture resident (O20). |
| F2 | Fork, enact and discard are orchestrated by a Python script and a shell script that copy directories and stop processes; the trunk does not run while branches exist. | `deep/fork/fork.py:125-160`; `deep/screenshot/hol/fork/vatForkScript.sml:620,635` (`fs_run`) | A fork resident that issues the cut and holds the branch table; the launcher is transport (S5; O23 running trunk). |
| F3 | Time is the wall clock read by the terminal front and injected to two roles. | `living_tool.c:318`; `livingScript.sml:427,438` (`snd = 255 ∧ kind = 7`) | A clock device resident with subscriptions (S6). |
| F4 | Delivery is by scanning a directory and sleeping; one file per message; one operating-system process per vat. | `board_ffi.c:139,179` | Transport may change freely below the cluster model (it is trusted to be that model); stated as a performance limit, not a design limit. |
| F5 | Moving a capture between machines is `tar` and a copy by hand. | `living.sh:75-76` | A network device resident and the boundary (G3.md, Networking). |

## What is not a fixity

Three things look fixed and are already general; they should be kept as they are.

- `host_prog` hosts any translated turn function (`deep/hol/host/vatHostScript.sml:440`). The universal
  resident is one more instance of it, so the vat, crash and resume theorems carry over unchanged.
- `cut_reachable`, `marker_copy`, `fork_refines` and `enact_exact` are stated over any family of vat trees.
  They need the address type widened (A4) and nothing else.
- The routing board is the state worker's (`living_board_is_worker`). Its law of epochs and grants is the
  right mechanism for every revocable thing in G3.md (focus, surfaces, exports); it needs unbounded epochs (B3)
  and a typed request encoding (B2).
