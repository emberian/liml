# The resident protocol

One message shape for everything that passes between residents: input events, requests and replies,
scripting, code, capabilities, upgrades, captures. It has the role Apple events and the Open Scripting
Architecture had on the classic Mac, with three things they lacked: references are capabilities, every
value is typed and checked where it lands, and the rules that make a running system capturable and
forkable are part of the message layer, so no program can leave them out.

Nothing here is built. The language that speaks this protocol is in [LANGUAGE.md](LANGUAGE.md) (Res); the
runtime that implements it is that document's `rturn`. Row numbers (A5, B1, ...) are from
[FIXITIES.md](FIXITIES.md).

Today (`deep/hol/living/livingScript.sml`, `deep/screenshot/hol/sys/vatSysScript.sml`): a message is at
most 60 bytes after a destination byte; the destination is a vat number anyone may write; the kind is a
small number from a table in a comment; the sender is a byte, the message index two bytes, the capture
colour a byte capped at 255, the surface epoch a byte; a reply is an unrelated message matched by hand.

## 1. Layers

| Layer | Unit | Who implements it | What it guarantees |
|---|---|---|---|
| Transport | frame | the cluster transport (trusted C today), modelled by `vatSys` / `vatCluster` | each frame delivered exactly once to the vat it names, in any order |
| Link | message | `link_in` / `link_out` inside `rturn` | whole messages; per-reference order; colour; world-bound sends held in a branch |
| Call | request, reply | `accept` inside `rturn` | typed decode; facet checks; one reply per slot; parking |
| Language | `ask`, `tell`, handlers | Res programs | see LANGUAGE.md |

Programs see only the last. The first is the existing specification machine with its index type widened.

## 2. Identifiers and the widened base

Every number in the protocol is an unbounded natural, encoded as a variable-length integer (seven bits per
byte, low group first). Nothing wraps. This removes B3.

- **Vat id** (`vid`): a list of naturals, the spawn path. A child of vat `p` is `p ++ [n]`, `n` taken from
  `p`'s allocation counter. Ids are therefore unique without an allocator, and a replay regenerates them.
  `[]` is the outside world (today's `usr = 255w`). The vats created when a cluster is first started are
  `[0]`, `[1]`, ...
- **Facet id**, **request number**, **object number**: naturals from the owning vat's one allocation
  counter, which only grows. No number is used twice in the life of a vat.
- **Epoch**: a natural kept per facet, raised when the facet is rebound. A reference carries the epoch it
  was issued at.
- **Colour**: a natural, the number of the capture in progress.
- **Message identity**: (sender vat id, index in the sender's spool), as in `vatSys`, with the index
  unbounded.
- **Interface and selector names**: an interface is named by the digest of its canonical declaration
  together with a version number; a selector by its name within the interface. The digest function is a
  fixed non-cryptographic hash inside a trusted cluster (it guards against confusion, not forgery).

A **reference** is `(vat id, facet id, epoch)`. It does not name a machine. Which node currently runs a
vat is a table the transport keeps, so moving a vat does not invalidate references to it.

**Changes to the base theories.** `vatSys` becomes `'r sys = <| pos : vid -> 'r vtree; out : vid -> frame
list; hist : vid -> (vid # num) list |>`, `usr = []`, `dest` reads an encoded vat id from the front of a
frame, and `rec_of u i m = 1w :: enc_vid u ++ enc_num i ++ body m`, padded to the record length. The
record length becomes a parameter `N` of `vatNode` (`rec_ok r ⇔ LENGTH r = N ∧ HD r = 1w`) and of the host
shim's buffer, chosen when the base is built (4096 is a reasonable value; today it is 64, B1). The
statements of `vatNode`, `vatHost`, `vatCut`, `vatMarker`, `vatCluster` and `vatFork` keep their shape.

One limit remains and is a refusal, not a wrap: an encoded reference must fit in a frame, so a spawn whose
child id would not fit is refused (`TooDeep`).

## 3. Frames and messages

A frame, as emitted (the transport prepends sender and index when it delivers, as `rec_of` does):

```
frame   = enc_vid dest ++ enc_num colour ++ enc_num stream ++ enc_num part ++ enc_num parts ++ bytes
```

`stream` numbers the messages this vat has sent to `dest`; `part` of `parts` numbers the pieces of one
message. `link_out` cuts a message into as many frames as it needs and emits them in one turn. `link_in`
collects the parts of each (sender, stream) in any arrival order and yields the message when it is whole.
A capture may fall between the parts of a message: the parts are separate events of the cut, and the
receiver's partial buffer is part of its image.

A message:

```
message = <| to     : (facet id, epoch) ;   -- with dest, the target reference
             at     : specifier ;           -- which part of the target (section 6); `here` if none
             iface  : (digest, version) ;   -- the interface as the sender knows it
             sel    : selector name ;
             seq    : num ;                 -- position in the sender's use of this reference
             arg    : value ;
             slot   : reference option |>   -- where the reply goes; absent for `tell`
```

That is the whole shape. A reply, a refusal, a code install, a capture marker and a pointer event are
messages of this shape to different facets with different selectors.

**Values** are encoded as tagged trees: integer, string, bytes, constructor name with arguments, tuple,
record, reference, selector, code (as its syntax tree), syntax, interface description, tag, receipt. The
decoder is typed: `dec : ty -> bytes -> value option`, with `dec τ (enc v) = SOME v` exactly when `v` has
type `τ`. A `ref I` is encoded with the interface its sender holds it at, and decodes at `ref J` when that
interface has the selectors of `J`. A `code K` is decoded by running the checker on the tree. Bytes that do
not decode never become a value.

**Order.** The spool reorders. Each selector declares what the receiver does about it:

- `ordered` (the default): messages sent through one reference by one vat reach the handler in the order
  sent. `link_in` holds back a message whose `seq` is ahead until the earlier ones have come.
- `latest`: a message older than one already delivered through the same reference is discarded. For view
  updates, clock ticks, sensor values. (Today's "newer cursor" test, done by the runtime.)
- `any`: delivered as it arrives.

There is no order between messages sent through different references or by different vats.

## 4. Capabilities

A reference designates a **facet**: an entry in the target vat's facet table.

```
facet = <| object ; allowed selectors (or all) ; tag ; epoch ; live ; parent facet ; one-shot |>
```

The runtime delivers a message to an object's handler only if the facet exists, is live, has the
message's epoch, and allows the selector; otherwise the sender's slot, if any, is refused with `Dead` or
`NotAllowed`. The handler is told the facet's **tag**, a value chosen by whoever made the facet. There is
no sender field: who is calling is known only as "the holder of the facet I tagged so".

The kernel interface `Facet`, understood by the runtime for every facet:

```
interface Facet = {
  restrict : {allow : selector list, tag : tag, once : bool} -> {it : ref, revoke : ref Revoker} ;
  query describe : unit -> iface ;
}
interface Revoker = { revoke : unit -> unit ;  rebind : ref -> unit }
```

- **Passing.** A reference is a value of a sendable type. Sending it in an argument or a reply gives the
  receiver the facet. Within a cluster nothing else happens: the encoded reference is the name.
- **Attenuating.** `restrict` makes a child facet in the target vat that allows a subset of its parent's
  selectors and carries a new tag, and returns it with its revoker. No forwarder object exists and the
  attenuator need not stay alive.
- **Revoking.** `revoke` clears the live bit of the facet and of every facet descended from it. Facet
  numbers are never reissued and nothing sets the bit again, so revocation is final (LANGUAGE.md T3(d)).
  Giving access again is issuing a new facet.
- **Rebinding.** `rebind r` points the facet at another object and raises its epoch. Messages sent at the
  old epoch are refused for ever. This is the display's "rewire", and the state worker's
  `wire_replaced_route_never_reappears`, for every reference.

The facet table is the state worker's board (`hol/liveStateScript.sml`: slot, epoch, birth, peer, grant
law) with slots that are unbounded numbers and a parent link. It should be implemented by reusing
`ws_step` as a prim, widened, and not by a second table with its own proofs.

**The meta facet.** Creating an object returns its ordinary facet and its meta facet, which speaks:

```
interface Meta = {
  query source  : unit -> ast list ;             -- the members, as syntax
  query state   : unit -> (field * value) list ;
  query pending : unit -> pending_info list ;    -- waiting strands: suspension point, captured variables,
                                                 -- expected reply type, parked reply, owed cases
  query holds   : unit -> ref list ;             -- the references in its state and strands
  query history : unit -> message_id list ;      -- the vat's journal filtered to this object
  check   : upgrade -> diagnosis ;               -- what would be owed, without installing
  install : upgrade -> (unit, diagnosis) result ;
  fill    : (hole * ast) -> (unit, diagnosis) result ;
  sever   : request -> unit ;
  kill    : unit -> unit ;
}
```

Inspecting and changing a resident is holding this facet. An authoring tool is a resident that was given
meta facets; it has no other power.

## 5. Requests, replies, errors

`ask r.m(a)` sends a message with a **slot**: a reference to a fresh one-shot facet of the asker, tagged
with the request number, speaking

```
interface Resolver R = { resolve : (R * receipt) -> unit ;  refuse : reason -> unit }
```

A reply is a message to that facet. Consequences of the slot being a capability:

- The callee may answer later, or pass the slot to someone else who answers (`defer`, delegation). The
  reply goes straight to the asker.
- One-shot is enforced where the facet lives: the first `resolve` or `refuse` that the asker's vat accepts
  kills the facet, and a second is refused with `Dead`. A fill is consumed at most once across crash and
  replay (the journal fixes which came first), and a fork gives each branch its own table (`slot_once`).
- A reply is checked like any message: it decodes at the type the waiting strand expects, or it is parked
  (section 8), or, if it is not a value of any version of that type, the slot stays open and the bytes are
  dropped. A rejected reply leaves the request pending (O24).

The **receipt** in `resolve` is `(answering vat, index of the answering turn in its journal, facet,
colour)`. In a trusted cluster "evidence that X happened" is "vat V's journal says so at position n"
(AMBITION.md), and this is that position, as data the program can keep and send.

**Refusals**, the whole list:

| Reason | Sent by | Meaning |
|---|---|---|
| `Dead` | runtime | no such facet, or revoked, or epoch out of date |
| `NotAllowed` | runtime | the facet does not allow this selector |
| `NotUnderstood` | runtime | the object has no handler and no delegate for it |
| `BadArg` | runtime | the argument does not decode at the selector's type |
| `NoPart` | runtime | the specifier names nothing |
| `Raised v` | runtime | the handler's segment raised `v` and was rolled back |
| `Severed` | runtime | the strand that owed the reply was removed by an upgrade or a kill |
| `TooDeep` | runtime | a reference would not fit in a frame |

In Res a refusal is the exception `Refused reason` raised at the `ask`. There is no time-out in the
protocol. A request to a vat that is down waits in its spool; a program that wants a limit asks a clock.

## 6. Object specifiers and the standard vocabulary

An Apple event could be addressed to "word 3 of paragraph 2 of document `x`" and resolved by the
application. Here a specifier is relative to a reference the sender holds, and names a part of that
object:

```
specifier ::= here
            | specifier . prop name
            | specifier . part name [ index n | named s | id k | first | last | every | where test ]
test      ::= prop name (= | < | contains) value | test and test | not test
```

`r @ part cards [index 3] . part fields [named "total"]` with selector `set` and argument `("text", "12")`
is one message. The runtime of the target vat resolves the specifier by reading the `part` and `prop`
fields the interface declares (LANGUAGE.md section 2), without running the object's code, and delivers to
the part. If a part is a reference to another vat, the runtime forwards the message with the rest of the
specifier and the same slot. `every` and `where` deliver to each match and resolve the slot with the list
of replies.

A specifier grants nothing: it is resolved through the facet the message arrived on, which must allow
descent (`deep` among its allowed selectors), and reaches only what the object's own parts reach. A typed
specifier is checked against the interface: `spec I J` is a path from an `I` to a part that speaks `J`.

Every object answers these, derived by the runtime from its declarations unless it defines its own
handler:

```
interface Scriptable = {
  query get    : key 'a -> 'a ;            -- a declared property
  set          : (key 'a * 'a) -> unit ;
  query count  : part_name -> int ;
  query exists : unit -> bool ;
  make         : (part_name * code K * value list) -> ref ;
  delete       : unit -> unit ;
  query describe : unit -> iface ;         -- selectors, properties, parts, versions: the dictionary
}
```

`describe` is the `aete` resource as a value. A recorded user action is a list of these messages, and a
list of messages is a program (LANGUAGE.md section 3, code as data).

## 7. The rules every program obeys because the runtime does

**Colour.** Each image keeps the highest colour it has consumed; every frame it emits carries that
colour; a capture `k` is the cut "journals before the first record of colour at least `k`, spools before
the first frame of colour at least `k`" (`deep/screenshot/hol/sys/vatMarkerScript.sml`). Since stamping is
two lines of `rturn`, `painted k` holds of the one program and `marker_copy_restore` applies to every
system of residents with no hypothesis about them. A capture is started by a kernel message `mark k` to
any vat, sent by whoever holds that vat's control facet.

**Fork.** A message addressed to the outside world (vat id `[]`) is a world effect. While an image's
`ispec` flag is set it does not emit such frames: it keeps them, in order, and the kernel selectors
`enact` and `drop` on the vat's control facet release or discard them. Starting a branch sets the flag in
every vat of the branch. `fork_refines` then says the world sees the outputs of one unforked run, for
every program.

**The outside world is reached only through ports.** A device (screen, keyboard, pointer, clock, disk,
network socket) is a facet of vat `[]`. The first vat of a cluster is handed the port references when the
cluster starts; everything else gets them, attenuated, from it. A program that was given no port cannot
affect the world, by LANGUAGE.md T3.

**Exactly once at the edge.** Between vats the transport discards a repeated frame by (sender, index). A
port receives each frame with that identity. That the device discards repeats is the hypothesis O22
names; this protocol supplies the identity it needs.

**Typed decode, confinement, slices, segment atomicity** are in LANGUAGE.md sections 4, 6 and 7.

## 8. Versions, and the upgrade obligation stated once

An interface declaration has a version number. Version `n + 1` may differ from `n` only by:

1. new selectors;
2. new optional fields, with defaults, in an argument record;
3. new constructors in a reply type that was declared open;
4. new properties and parts.

For each reply type that grew, the declaration carries an adapter `down : R' -> R option`, pure code,
which by default is the identity on old constructors and `None` on new ones. Anything else is a new
interface with a new digest.

A request carries the version its sender knows. Rules:

- **A newer callee** decodes an old request by filling defaults. It replies at its own version, applying
  `down` to the sender's version when that succeeds.
- **An older callee** refuses a selector it lacks with `NotUnderstood`, and ignores optional fields it
  does not know.
- **A reply the asker cannot read** (a constructor newer than the waiting strand's type, `down` gave
  `None`) is **parked** with the strand: kept, not dropped, not handed to a default arm.

**The upgrade obligation.** For every resident: when code is installed into an object, each strand of that
object that waits for a reply of type `R`, where the new code's version of that type is `R'`, continues
unchanged for every reply `down` accepts, and the installer owes one arm for each constructor of `R'` that
`down` rejects. Nothing else is owed, the runtime computes the list (`Meta.check`), refuses an install that
leaves it non-empty, and delivers parked replies to the new arms. The theorems are LANGUAGE.md T4; they
replace the proof done by hand for one counter (D2).

An upgrade is a message, so it is a journal record: where it falls among the vat's other inputs is fixed
by the journal and is the same on replay. For a conservative upgrade that position cannot be observed
(T4(b)).

## 9. Addressing in three scopes

| | Inside a vat | Across a trusted cluster | Across an untrusted boundary |
|---|---|---|---|
| Name of a target | reference `(vat, facet, epoch)` | the same reference | an index into a table the two gates share |
| Carried by | the image's own queue; no journal record (the turn that caused it is journalled) | frames through the spool, journalled by the receiver | frames through a port; the gate journals what it receives |
| Passing a reference | copy | copy | the gate makes a table entry and sends its index |
| Types | checked by the decoder | checked by the decoder; the sender's claim about a reference's interface is correct by LANGUAGE.md T2 | checked by the decoder; nothing claimed is believed |
| Receipts | journal positions | journal positions | a claim by the peer, typed differently |
| Capture and fork | the vat is the unit | colours; world-bound sends held | the peer is the outside world |
| Upgrade | per object | section 8 | section 8, and interface declarations are fetched and checked, not trusted by digest |

**Inside a vat.** A send to an object of the same vat goes to that object's mailbox through the same
`accept`, with the same facet checks and typed decode. It is not a frame and not a journal record. An
object cannot tell whether its correspondent is in its vat.

**Across the cluster.** As section 3. The transport's table from vat id to node is not part of any
reference. Moving a vat is moving its journal (or its snapshot and the journal after it) and changing the
table; frames in flight during a move are O9's open case.

**Across an untrusted boundary.** Two clusters meet through a pair of **gate** residents, one on each
side, joined by a network port. What changes:

1. *Names.* The peer never sees a reference. Each gate keeps an export table (index to local reference)
   and an import table (index to a local proxy facet it made). A foreign message names an export index; a
   foreign cluster can reach exactly what was exported to it, whatever numbers it sends. Local vat ids,
   facet ids and epochs do not cross.
2. *Authority passes through the gate.* Every path between inside and outside goes through the gate's
   tables, so dropping a peer's export table cuts every path: the interposition law O12 asks of a
   membrane, obtained as a corollary of T3 for this one resident. Passing a reference to a third cluster
   is done by proxy through the gate; direct hand-off between clusters is not designed.
3. *Types are checked and never assumed.* True inside the cluster too; at the boundary it is the only
   defence. Global guarantee 3 of LANGUAGE.md (no type refusals) is not claimed across the boundary.
4. *Evidence.* A receipt from outside is "the peer says". It is typed `claim`, not `receipt`, and a
   program that needs more must check something the peer cannot fake, which this project has no means to
   do (no cryptography, by decision).
5. *Captures and forks stop at the gate.* The peer is not painted and does not hold its outputs. To the
   cluster it is the outside world: what it sends is journalled input at the gate, what is sent to it is a
   world effect, held in a branch and released once.
6. *Liveness and resources.* A peer can flood, stall, or never answer. Limits on message size, pending
   slots and table size are the gate's policy; requests across the boundary may wait for ever, as any may.
7. *Versions.* Interface declarations that arrive from outside are checked as code is; a digest names
   nothing until its declaration has been received.

## 10. What is not designed

- Promise pipelining (sending to the result of an unanswered request). The slot being a reference makes
  the encoding natural; the typing and the ordering rule are not worked out.
- Hand-off of a reference between two untrusted peers without proxying.
- Subscriptions (publish and subscribe) as protocol rather than as a pattern over `tell` and `latest`.
- A message larger than memory; streaming.
- Reclaiming facets, export table entries and held parts of messages that will never complete.
