# The machine: a manual

The hardware of the fantasy G3 ([G3.md](G3.md)): a fixed set of devices, implemented in Rust under
`machine/`, that compiled ML programs reach through foreign calls. This file is meant to be enough to write
software for the machine without reading the Rust. For each device it gives the calls, the byte layouts,
the limits, and the **contract**: what software may assume. The contract is also what a theorem about a
program on this machine takes as its hypothesis about the foreign-function oracle, so each is given a
second time as a HOL definition. Those definitions are **unbuilt text**: no theory file holds them yet
(queued in OPEN.md, O32).

Status words used below. **Runs**: implemented and exercised on arm64 macOS. **Tested**: there is a test,
named in section 16, that compares the device with its reference model under the faults listed there.
**Unbuilt**: specified here, not implemented. Nothing in `machine/` has been run on Linux or x86-64.

Contents: 1 the machine at a glance; 2 the one rule; 3 the vat link; 4 video; 5 input; 6 clock;
7 sound; 8 store; 9 parameter memory; 10 network; 11 serial line; 12 infrared; 13 the machine describes
itself; 14 capture, fork, several people; 15 the programs compiled before the machine existed, and what
the C was trusted for; 16 tests; 17 what is left in C, what is unbuilt, what is untested.

---

## 1. The machine at a glance

| | Fixed at | Why this and not a choice |
|---|---|---|
| Screen | 1024 x 768 pixels, 24-bit RGB, one mode | The iMac's largest mode, at the depth its 6 MB video option gave. One mode means one frame type in every capture, replay, readback and theorem. |
| Retrace | 60 per second | The classic Mac's tick. Every host display does it. |
| Pointer and keys | up to 4 seats; buttons 0 to 2; keys by USB HID usage; text as Unicode scalars | A key code names a place on the keyboard on every host. Seats: section 14. |
| Sound out | 16-bit stereo at 44100 Hz; a 65536-frame queue; 4 tone voices; one 8-bit sample channel | The G3's rate and width. The tone voices exist because an interpreted language cannot make 44100 samples a second. |
| Sound in | 16-bit stereo at 44100 Hz, in blocks of 1024 frames | As the G3. |
| Store | named cells of bytes, atomic and durable | Section 8. No blocks, no directories as objects: what the software above needs is "this value is now safely there". |
| Parameter memory | 256 bytes and a count of starts | As the Mac's PRAM. |
| Clock | microseconds since power-on; calendar time on request, as seconds since 1904-01-01 UTC | The Mac's epoch. |
| Network | frames of at most 1400 bytes between 6-byte stations | Fits one UDP datagram inside one Ethernet frame. |
| Serial | one line, a stream of bytes | Section 11. |
| A record | at most 16 MiB | The largest single thing the link carries. |

All integers in commands and events are little-endian. `u16`, `u32`, `u64` are unsigned of that many bits.

---

## 2. The one rule

**The machine is a source of events and a sink of commands.**

- Everything a program learns from outside itself arrives as a record returned by `g3recv`. A program that
  appends every such record to its journal before acting on it (`g3jput`), and after a restart reads the
  journal back (`g3jget`) before asking for anything new, behaves after the restart as it did before: the
  vat discipline of `deep/hol/host`.
- A command's reply is a function of the commands this program has issued so far. Nothing about the world
  comes back from a command. So the journal determines the run.

### The calls

A CakeML foreign call `#(name) c a` calls the C symbol `ffi<name>(c, clen, a, alen)`: `c` is the argument
(bytes the callee only reads), `a` a byte array the callee may write. There are five:

| Call | `c` | `a` on return |
|---|---|---|
| `g3jget` | ignored | the next journal record, or "none" at the end of the journal |
| `g3recv` | ignored | the next record from outside: blocks until there is one |
| `g3jput` | a record | untouched; returns when the record is durable |
| `g3emit` | a frame | untouched; returns when the frame is durable in this vat's spool |
| `g3cmd` | `port :: op :: arguments` | `a[0]` = status, then whatever the operation says |

`g3jget` and `g3recv` fill `a` as `status, length u32, bytes`: status 0 = none (only `g3jget`), 1 = a record
of `length` bytes follows, 3 = the record needs `5 + length` bytes and `a` is smaller: nothing was consumed,
call again with a larger array. An array smaller than 5 bytes ends the process (exit 5).

`g3cmd` status: 0 done; 1 no such device or operation in this process; 2 malformed, nothing was done;
3 an effect asked of a branch, not performed (section 14).

The process ends with: 0 when the program calls `cml_exit 0`, the console window is closed, or the file
`$G3_DIR/stop` exists while nothing is deliverable; 2 a bad environment; 3 no memory for the heap; 4 the
host failed an operation the link cannot do without (a full disk under `g3jput` or `g3emit` is this: the
process stops, and a later start resumes); 5 the calling convention was broken; 6 the files are not what
this program produces (a damaged journal, or a replay that emits something else than the spool holds).

### Records

A record's first byte is its kind:

- **1, a delivery**: `1 :: enc_vid sender ++ enc_num index ++ frame`. Message (sender, index) of the spool,
  addressed to this vat.
- **2, a device event**: `2 :: port :: kind :: bytes`.

`enc_num` is LEB128 (seven bits a byte, low group first, at most ten bytes, the shortest form).
`enc_vid p = enc_num (LENGTH p) ++ FLAT (MAP enc_num p)`; a vat identifier is its spawn path
([PROTOCOL.md](PROTOCOL.md) section 2); `[]`, one zero byte, is the outside world.

### Ports

| Port | Device | Commands | Events |
|---|---|---|---|
| 0 | system | 1 DESCRIBE, 2 VIEWPORT, 3 RETIRE | 1 BOOT, 2 OVERRUN, 3 DESCRIPTION |
| 1 | video | 1 SPANS, 2 CURSOR, 3 BLIT, 4 READ | none |
| 2 | input | none | 1 DOWN, 2 UP, 3 MOVE, 4 KEY, 5 KEYUP, 6 WHEEL |
| 3 | clock | 1 TICKS, 2 TIMER, 3 RTC | 1 TICK, 2 TIMER, 3 RTC |
| 4 | sound | 1 PCM, 2 NOTE, 3 SAMPLES, 4 INPUT, 5 WATERMARK, 6 FLUSH, 7 POSITION | 1 DRAINED, 2 IN, 3 POSITION |
| 5 | store | 1 PUT, 2 SET, 3 GET, 4 LIST, 5 DEL | 1 DONE, 2 DATA, 3 NAMES |
| 6 | parameter memory | 1 WRITE | 1 FAILED |
| 7 | network | 1 SEND | 1 FRAME |
| 8 | serial | 1 DIAL, 2 ANSWER, 3 WRITE, 4 HANGUP | 1 UP, 2 DATA, 3 DOWN |
| 9 | infrared (unbuilt) | 1 BEAM | 1 IN RANGE, 2 FRAME, 3 OUT OF RANGE |

### Starting, and replay

Environment of a machine process: `G3_DIR` (the machine's directory), `G3_VAT` (this vat, as `0.3.1`;
default `0`), `G3_CONSOLE=1` (this process has the devices; without it `g3cmd` answers 1 and no event ever
arrives), `G3_VIDEO=none` (no window), `G3_BRANCH=1` (section 14), `G3_ORDER=high`, `G3_SYNC` (section 8),
`G3_NET`, `G3_NET_IF`, `G3_NET_PEERS`, `G3_NET_KEY` (section 10), `CML_HEAP_SIZE`, `CML_STACK_SIZE` (MiB;
defaults 256 and 64).

A process is **replaying** from its start until its first `g3recv`. While replaying, video commands are
applied, so the screen is rebuilt, and every other command is accepted and discarded, so nothing is done
twice. The first record `g3recv` ever returns in a console process is the event **BOOT**:

```
2, 0, 1, boots u32, seconds u64, micros u32, zone i32, station[6], width u16, height u16,
         branch u8, pointer x u16, pointer y u16, buttons u8, parameter memory[256]
```

`boots` counts the starts of this machine directory; `seconds` since 1904-01-01 UTC with `micros` and the
local zone's offset in seconds; `branch` is 1 in a branch; `buttons` is always 0. BOOT means: the volatile
state of every device is gone. No tone is sounding, the sound queue is empty, no timer is set, ticks are
off, the serial line is down, every key and button is up, and **a request issued before BOOT that has not
been answered will not be** (ask again; section 8 says why that is safe).

Contract (unbuilt HOL; `c` ranges over commands, `e` over events):

```
(* unbuilt *)
machine_oracle : (journal # cmd list # live) ->
  g3jget  : returns EL i journal for the i-th call while i < LENGTH journal, then none
  g3recv  : returns a record r with deliverable st r \/ device_event st r;  sets live
  g3jput r: journal := journal ++ [r]                    (durable on return)
  g3cmd c : reply = dev_reply (cmds ++ [c]);  cmds := cmds ++ [c]
            world effect performed iff live /\ ~branch /\ class c = Effect, at most once
            video state = FOLDL video_step vram0 (FILTER is_video cmds)       (live or not)
```

---

## 3. The vat link

One process is one vat. Vats exchange frames through a spool that every process of the machine can read.
Runs; tested.

```
$G3_DIR/j/<vid>.g3j    the journal of vat <vid>: the records it passed to g3jput, in order
$G3_DIR/out/<vid>.g3s  the spool of vat <vid>: the frames it passed to g3emit; record n is message (vid, n)
$G3_DIR/out/w.g3s      the outside world's spool (the tool `g3 winject DIR VID TEXT` appends to it)
```

Both are **logs**: `"G3LOG" 00 01 0A`, then records `length u32, crc u32, bytes`, the checksum (CRC-32) over
the length and the bytes. A frame is `enc_vid dest ++ bytes`; the link reads only `dest`.

- `g3emit`: the n-th emit of a process (from 0) is message (vid, n). If the spool already holds it with the
  same bytes, nothing is written: an earlier process of this vat sent it. With other bytes the process ends
  (exit 6).
- `g3recv` delivers a message addressed to this vat that no record of its journal acknowledges: the lowest
  (sender, index) it has read, or with `G3_ORDER=high` the highest. Delivery does not consume: until a
  delivery record for it is in the journal, the message will be delivered again.
- `g3jput` of a delivery record is the acknowledgement, and the only one. Before the record is appended, the
  message it acknowledges is made durable in its sender's spool.
- A journal record that is not a delivery (a device event) is appended as given.

**Contract.** In every state reachable through kills of any process inside any operation, loss of power
(with `G3_SYNC=power`, section 8) and a disk that fills:

1. no journal acknowledges a message twice, and every delivery record is a message of the spool, addressed
   to that vat, with its bytes;
2. a message, once any `g3emit` returned for it, is in the spool with those bytes for ever; a record, once
   `g3jput` returned, is in the journal at that position for ever;
3. after a stop, a journal holds its acknowledged records and at most the one record whose `g3jput` was cut
   short, whole;
4. a record or frame is in a log entirely or not at all; a log with a bad record followed anywhere by a
   whole one is refused (exit 6), so an edited journal is detected unless its checksums were recomputed.

These are the hypotheses `vatCluster.cstep` makes of the transport (the spool is a durable map that only
grows; a repeated emit is dropped by sender and index; a message is acknowledged by a journal entry;
delivery is in any order), now with records of any length and identifiers that are paths, which is the
transport T-WIDE of G3.md needs. Unbuilt HOL:

```
(* unbuilt *)
link = <| spool : (vid # num) |-> byte list ;  jrn : vid -> record list |>
emit v n f l   = if (v,n) IN FDOM l.spool then (if l.spool ' (v,n) = f then SOME l else NONE)
                 else SOME (l with spool := l.spool |+ ((v,n), f))
deliverable l v (s,i) = (s,i) IN FDOM l.spool /\ dest (l.spool ' (s,i)) = v /\
                        ~MEM (s,i) (MAP header (FILTER is_delivery (l.jrn v)))
jput v r l     = l with jrn := (v =+ l.jrn v ++ [r]) l.jrn
stop v pending l = l  \/  (pending = SOME r /\ jput v r l)          (* 3 above *)
```

`g3 run DIR PROGRAM` is the launcher: it starts a process running `PROGRAM` for vat `0` (the console) and
for every vat identifier that some spool frame is addressed to, restarts one that dies, and stops when
`DIR/stop` exists (PID files `DIR/pid/<vid>.pid`). It reads destinations and nothing else: a vat is born
by being sent its first message (G3.md S1).

**A viewport for a vat, and the end of a vat's process** (system port; runs, exercised by the living
desktop, no fault test yet). A fork made by the language runtime is a new vat, and so a new process
with no devices. **2 VIEWPORT** `on u8, vat` (the vat as text, `0.5`): with `on` not 0 that vat's
process gets a console of its own, as a branch (section 14): its own window, input, sound and retrace,
and every effect refused; with 0 it loses it. **3 RETIRE** `vat`: the vat's process is ended and not
started again; its journal and spool stay, so nothing a capture needs is lost. Both are views in the
table of classes: they change what is shown at this machine and nothing outside it. The machine only
writes `$G3_DIR/view/<vat>` or `$G3_DIR/gone/<vat>`; the launcher acts on the files, ending a process
whose console must change (it resumes from its journal). The launcher stops the machine when the
window of vat `0` is closed; closing a branch's window ends that viewport only.

**The machine room.** `g3 winject DIR VAT --file F` injects the bytes of `F` (an Install is binary;
`res/build/resboot frame` makes one). While a console process runs, creating `$G3_DIR/shot` makes it
write video memory to `$G3_DIR/shot.bmp` and remove the file: the screen as it is, with or without a
window. `g3 vshow CMDS OUT.bmp` applies a file of video commands (`length u32, op, arguments`) to a
blank screen. None of the three is visible to a program.

---

## 4. Video (port 1)

Video memory is 1024 x 768 pixels of three bytes (red, green, blue), black at power-on. Runs; tested.

**1 SPANS.** The arguments are spans, one after another, to the end of the command:

```
span  = y u16, x0 u16, x1 u16, mode u8, alpha u8, paint
paint = 0, r, g, b                                   Solid
      | 1, bits[8], ax u8, ay u8, fg r g b, bg r g b  Pattern, 8 x 8
      | 2, (r, g, b) * (x1 - x0)                      Run, one colour a pixel
mode  = 0 Copy | 1 Or | 2 Xor | 3 Bic | 4 Blend
```

For each x with `x0 <= x < x1`, pixel (x, y) becomes `xfer mode src dst`, channel by channel, where `src`
is the paint's colour at (x, y): for a pattern, `fg` if bit `(x - ax) mod 8` (most significant bit
leftmost) of byte `(y - ay) mod 8` is 1, else `bg`. Copy = src; Or = dst AND src; Xor = dst XOR NOT src;
Bic = dst OR NOT src; Blend = (src * alpha + dst * (255 - alpha)) DIV 255. Pixels off the screen are left
alone (a Run still carries a colour for them). `x1 < x0`, a mode above 4, a paint above 2, or a command that
ends inside a span makes the whole command malformed: status 2 and no pixel changes. Spans apply in order.
One command is atomic with respect to the screen: no retrace shows part of it.

**2 CURSOR.** `bits[32], mask[32], hx u8, hy u8`: a 16 x 16 pointer, rows of two bytes, most significant
bit leftmost; where the mask is 1 the pointer is black (bit 1) or white (bit 0). The device draws it at
seat 0's pointer with (hx, hy) on the point. It is not in video memory and READ does not see it. No
arguments: no pointer (the host's is shown).

**3 BLIT.** `x u16, y u16, w u16, h u16`, then `w * h` pixels of 3 bytes, row by row; Copy.

**4 READ.** `x, y, w, h`; `a` must hold `1 + 3 * w * h` bytes and receives the pixels (black off-screen).
Video memory is a function of the commands issued, so READ obeys the rule of section 2.

**Timing.** A command completed before a retrace is on the screen at the one after it at the latest. With
a host display of more pixels the window repeats pixels; it never filters.

**Contract.** Video memory is `FOLDL vstep (\p. black) cmds` for the video commands issued, live or
replaying. What the person sees at a retrace is video memory at some moment between two commands, with the
pointer over it. That the window shows it and that the eye sees it are trusted (section 15).

```
(* unbuilt; desk/hol/qdSpanScript.sml states the same for desk's spans *)
xfer Copy s d = s            xfer Or s d = d && s          xfer Xor s d = d ?? ~s
xfer Bic s d = d || ~s       xfer (Blend a) s d = n2w ((w2n s * a + w2n d * (255 - a)) DIV 255)
span (y,x0,x1,m,pt) v = \(x,y'). if y' = y /\ x0 <= x /\ x < x1 /\ x < 1024 /\ y < 768
                                  then MAP3 (xfer m) (paint_at pt x y) (v (x,y')) else v (x,y')
vstep v (SPANS msg) = if well_formed msg then FOLDL (\v s. span s v) v (spans msg) else v
```

The machine has no font, no rectangle fill, no clipping region and no scrolling: those are software
(peer `desk`). There is no second buffer to flip: atomicity is per command.

---

## 5. Input (port 2)

Events only. Each is 20 bytes after the port. Runs; the queue is tested.

```
kind u8, mods u8, x u16, y u16, code u16, ch u32, t u64
kind: 1 DOWN  2 UP  3 MOVE  4 KEY  5 KEYUP  6 WHEEL
mods: 1 shift | 2 control | 4 option | 8 command | 16 caps lock | 32 this KEY is a repeat | seat * 64
```

`x`, `y`: the seat's pointer in pixels at the time of the event. `code`: the button (0 main, 1 secondary,
2 middle) for DOWN and UP; the key's USB HID usage (Keyboard/Keypad page: A is 4, Return 40, the arrows
79 to 82, left shift 225) for KEY and KEYUP; the vertical scroll as a signed 16-bit number of pixels for
WHEEL. `ch`: for KEY, the Unicode scalar the key produced under the host's layout, or 0. `t`:
microseconds since power-on.

**Contract** (the queue between every device and `g3recv`):

- events are delivered in the order they happened;
- a MOVE that happens while the newest waiting event is a MOVE of the same seat replaces it (the program
  sees the latest position, not every position);
- at most 1024 events wait. One that would be the 1025th is lost, and the next event delivered is
  `2, 0, 2, n u32` (OVERRUN): `n` events were lost since the last OVERRUN. Nothing is lost silently;
- every key and button is up at BOOT, whatever the journal says was down before it.

That a key press on the host produces the right code and character is trusted to the host's window
system and the `winit` crate.

---

## 6. Clock (port 3)

- **1 TICKS** `on u8`: while on, each retrace delivers the event `1 TICK: n u32, missed u16, t u64`: the
  retrace count since power-on and the time. A tick that happens while a tick is waiting is not queued: the
  waiting tick's `missed` is raised. Ticks are off at BOOT: a program that wants none writes none to its
  journal.
- **2 TIMER** `id u32, delay u64` (microseconds): the event `2 TIMER: id u32, t u64` is delivered at the
  first retrace at least `delay` later. Timers do not survive BOOT.
- **3 RTC**: the event `3 RTC: seconds u64, micros u32, zone i32` (as in BOOT).

Contract: `t` never decreases within a boot; `n` rises by `1 + missed` from one TICK to the next; a TIMER
event comes no earlier than asked and at most once. Nothing bounds how late. The calendar time is the
host's and is a Question (section 14): its answer is an input like any other.

---

## 7. Sound (port 4)

Runs; the mixer is tested. Output is the sum, clipped to 16 bits, of three sources:

- **1 PCM** `(left i16, right i16) *`: frames for the queue (65536 frames; a command's frames beyond that
  are dropped). When the queue is empty it contributes silence.
- **2 NOTE** `voice u8 (0..3), wave u8 (0 square, 1 triangle, 2 sine, 3 noise), hz u16, ms u16, vol u8`:
  a tone, after the tones already queued on that voice; amplitude `32 * vol`.
- **3 SAMPLES** `rate u16`, then signed 8-bit mono samples, played at `rate` after those already queued.
- **4 INPUT** `on u8`: while on, the event `2 IN`: 1024 frames `(left i16, right i16)` from the host's
  microphone.
- **5 WATERMARK** `n u32`: once, when the PCM queue holds `n` frames or fewer, the event
  `1 DRAINED: played u64` (frames given to the speaker since power-on). This is how a program streams.
- **6 FLUSH**: empties everything queued.
- **7 POSITION**: the event `3 POSITION: played u64, queued u32`.

**Contract.** The PCM frames accepted are played in order, each once, with silence only where the queue was
empty. A note lasts `ms * 44100 DIV 1000` frames at `hz`. Sound is a View and volatile: nothing queued
survives BOOT, sound commands issued while replaying are discarded, and to resume a sound a program asks
POSITION while playing and remembers what it was told (the answer is in its journal).

```
(* unbuilt *)   pcm_write fs q = q ++ TAKE (65536 - LENGTH q) fs
                pcm_play n q   = (TAKE n q ++ REPLICATE (n - LENGTH q) silence, DROP n q)
```

Trusted: the host's audio system, the `cpal` crate, and the conversion from 44100 Hz to the host's rate
(linear interpolation). When the host has no output device the machine runs silent and the queue is not
drained.

---

## 8. Store (port 5), and durability

Named cells of bytes under `$G3_DIR/disk`. A name is 1 to 200 bytes of `A-Z a-z 0-9 . _ - /` in which no
component is empty or begins with a dot. Every command begins `req u32, name length u8, name`; its answer
is an event carrying `req`. Runs; tested.

| Command | After the name | Event |
|---|---|---|
| 1 PUT | the bytes | `1 DONE: req, status`: 0 created; 1 it was there with these bytes; 2 it is there with others (unchanged) |
| 2 SET | the bytes | `1 DONE: req, status`: 0 the cell now holds them |
| 3 GET | `offset u32, length u32` | `2 DATA: req, status, whole length u32, bytes` (at most 1 MiB a command) |
| 4 LIST | nothing (the name is a directory; length 0 for the top) | `3 NAMES: req, status`, names separated by newlines |
| 5 DEL | nothing | `1 DONE: req, status` |

Other statuses: 3 no such cell; 4 the disk is full and nothing changed; 5 the host failed and nothing is
known to have changed; 6 a bad name.

**Contract.** The store is a finite map from names to bytes.

- An operation happens entirely or not at all: after a kill, a loss of power or a full disk the map is the
  one before the operation or the one after it. A cell never holds part of a value.
- When DONE says 0 or 1 the change is durable.
- PUT is idempotent, which is what exactly-once needs of a device (O22, T-ONCE of G3.md): a program that
  did not get its DONE, because the process stopped, issues the same PUT again after BOOT and learns 1.

```
(* unbuilt *)
PUT n b m = if n IN FDOM m then (if m ' n = b then (1, m) else (2, m)) else (0, m |+ (n,b))
SET n b m = (0, m |+ (n,b))      DEL n m = if n IN FDOM m then (0, m \\ n) else (3, m)
any of them may answer 4 or 5 and leave m;   stop_inside op m = m \/ SND (op m)
```

**Durability** is one setting for everything the machine writes (journals, spools, cells, parameter
memory), `G3_SYNC`:

| `G3_SYNC` | A returned write survives | Cost |
|---|---|---|
| `power` | loss of power: the drive is told to flush (`F_FULLFSYNC` on macOS) | milliseconds a write |
| `os` (default) | a crash of the operating system; on macOS not necessarily loss of power. This is `fsync`, what the C shims did. | small |
| `process` | the death of the process only | none |

The contracts of sections 3, 8 and 9 hold against loss of power when `G3_SYNC=power` and the host's file
system keeps its word; otherwise against the weaker stop the table names. The tests model a disk with a
durable and a volatile state and check the `power` reading.

---

## 9. Parameter memory (port 6)

256 bytes that survive power-off, delivered whole in BOOT. **1 WRITE** `offset u8, bytes`. A write is
atomic and durable: after any stop the memory is the old 256 bytes or the new. If the host fails the
write, the event `1 FAILED` is delivered and the memory is unchanged. The count of starts lives beside it
and rises by one at each BOOT. File `$G3_DIR/pram`. Runs; tested.

---

## 10. Network (port 7)

**1 SEND** `dst[6]`, then at most 1400 bytes. Event **1 FRAME**: `src[6], dst[6], payload`. A station hears
frames addressed to it or to `ff ff ff ff ff ff`, and never its own. Its address is made at the machine's
first start and kept in `$G3_DIR/station`. Runs on real UDP sockets; tested on one machine.

**Contract.** Every FRAME delivered was sent, with that source, destination and payload, by a station of
this wire. A frame sent may be delivered never, once or several times, in any order with respect to other
frames. Nothing else: no delivery, no order, no single delivery, no timing. A full event queue loses
frames like a bad wire does.

```
(* unbuilt *)   wire = frame bag                       send f w = BAG_INSERT f w
                recv st w f = BAG_IN f w /\ (f.dst = st \/ f.dst = broadcast) /\ f.src <> st
```

This is the wire G3.md section 4 assumes inside a cluster ("delivers only what the other sent"; order,
timeliness and single delivery not assumed). Removing repeats and waiting for the lost is the software's:
between vats it is already done by (sender, index).

**What carries it.** A wire is a UDP port (`G3_NET=<port>`, default 7133; `G3_NET=off` for none). Stations
join one multicast group (239.71.51.7) on one interface and send each frame there and to each address in
`G3_NET_PEERS=host:port,...`. A datagram is `"G3", dst, src, payload, tag`.

- **Between processes on one Mac**: nothing to configure. The interface is loopback and the tag is a
  CRC-32. Every sender is a process on this machine, datagrams from any other address are dropped, and
  "not forged" rests on that, as the spool directory's integrity does.
- **Between machines**: `G3_NET_IF=<this machine's address>` and/or `G3_NET_PEERS`, and
  `G3_NET_KEY=<file>` on every station. The tag is then the first 16 bytes of BLAKE3 keyed with the hash of
  that file, and a datagram whose tag does not verify is dropped. Without a key the machine refuses to
  start on a wire that leaves it (exit 2). "Not forged" then rests on the key and on BLAKE3. A recorded
  frame sent again by someone else is a repeat, which the contract already allows. Nothing is encrypted.

Trusted: the `blake3` crate; the host's UDP; whoever holds the key file.

---

## 11. Serial line (port 8)

One point-to-point line with a modem's manners. **1 DIAL** `address` and **2 ANSWER** `address` (text,
`host:port`; ANSWER waits for one caller); **3 WRITE** bytes; **4 HANGUP**. Events `1 UP: session u32`,
`2 DATA: session, bytes`, `3 DOWN: session`. Runs over TCP; tested.

**Contract**, per session: the bytes delivered are a prefix of the bytes the other end wrote, in order,
none twice. When the carrier drops, how long a prefix arrived is not known to the sender. Bytes written
with no carrier go nowhere. A session number is never reused (its top 16 bits are the boot count). The
line does not survive BOOT.

Why this is a different contract from the network and not a convenience over it: it has order and no
repeats, which the wire lacks, and it has a session that ends, which the wire has no notion of. A
program on the wire must tolerate reordering for ever; a program on the line must tolerate being cut off
once. The G3's modem and its Remote Access were this. Who is at the other end is whoever answered at the
address: the line authenticates nobody.

---

## 12. Infrared (port 9): unbuilt

Specified because its contract is the third distinct one, and the one the boundary between two people's
machines needs (G3.md section 4, ring 2): **1 BEAM** payload (at most 1400 bytes) goes to whatever machine
is in range; events `1 IN RANGE`, `2 FRAME: payload`, `3 OUT OF RANGE`. Contract: no addresses; frames may
be lost but arrive in the order sent and none twice; and **nothing is known about the sender**. A beam is
an introduction that carries no authority, where a frame on the wire comes from one's own cluster. In this
build `g3cmd` on port 9 answers 1.

---

## 13. The machine describes itself (port 0)

**1 DESCRIBE** is answered by the event `3 DESCRIPTION`: text, one fact a line, constant for a build and a
configuration. It is how a resident shows a person, from inside the image, what it is running on and what
that is trusted for:

```
machine fantasy-g3 1
video 1024 768 rgb24 60hz
sound 44100 s16 stereo voices 4
input seats 4 keys usb-hid
net mtu 1400 loses repeats reorders never-forges
serial ordered prefix-on-hangup
store cells atomic durable
pram 256
op 1 1 view video.spans          (one line for each operation: port, op, class, name)
...
branch 0
durability os
trusted host-os files-as-synced clock audio-driver window-system udp-delivery keyed-blake3-if-keyed
trusted this-library moves-bytes decides-nothing-about-messages
replay video-reapplied others-discarded
manual design/MACHINE.md
```

The classes are the three of G3.md S6, and they are what a runtime needs to treat devices uniformly
under capture and fork: a **view** is shown or sounded for whoever is at this machine; an **effect**
changes something outside the image; a **question** asks the world something and its answer is an input.

---

## 14. Capture, fork, several people

The machine is built so that the whole of it can be captured while in use, continued elsewhere, and run
twice from one moment. What that asks of each device, and what was done about it:

**Capture in the middle of anything.** A capture is a consistent cut of journals and spools
(`vatMarker`); the machine adds no state of its own to it. Every input is a record the program journalled,
so a capture taken between a button's DOWN and its UP, between two keys, or between two parts of a message
holds exactly that. The screen is not captured: it is rebuilt by replay, which is why video commands are
the one kind applied while replaying. What cannot be carried to another machine is said at BOOT, in the
journal, so the image knows it: the buttons are up (a window manager that was mid-drag decides whether the
window stays in the hand or drops; the hardware does not pretend the button is still held), the sound
queue is empty (POSITION answers, kept in the journal, say how far it got), the line is down, timers are
gone, unanswered requests are void. Tested: `tests/kill9.sh` steps 1 and 2.

**Fork: two living machines from one moment.** Copy the directory (for one vat, its journal is the cut;
for several, the capture tool's cut) and start the copy with `G3_BRANCH=1`. Then:

| Class | In a branch |
|---|---|
| View (video, pointer, sound, ticks, timers) | The branch has its own: its own window, rebuilt by replay, its own sound, its own retrace. Two desktops are on the host's screen at once. |
| Question (RTC, store GET and LIST, POSITION, DESCRIBE) | Asked for real. The answer is journalled by the branch that asked. |
| Effect (store PUT, SET, DEL; parameter memory; network SEND; serial; infrared) | **Refused: status 3, nothing happens.** |

Holding a branch's outputs until it is enacted, and releasing them once, in order, is done above the
machine by the language runtime (`hold_world` in `rturn`, LANGUAGE.md; `fork_refines` is about that). The
refusal here is the guard under it: a branch has no wire, no line and a read-only disk, whatever the
software above believes, and it can see that it was refused. Enacting a branch is starting it again
without `G3_BRANCH`; BOOT tells it (`branch` 0) and its held effects go out through the same commands.
Both branches keep the station address: to the world they are one station, of which at most one speaks.
Tested: `tests/kill9.sh` step 4.

**Several people at one image.** An input event carries a seat, 0 to 3. Seat 0 is this machine's keyboard
and pointer. Others write 13-byte records `seat, kind, mods, x u16, y u16, code u16, ch u32` to the pipe
`$G3_DIR/seat` (`g3 seat DIR SEAT KIND X Y CODE CH`); the machine stamps the time and queues them with
everything else, so two people's events have one order, the journal's. The device draws seat 0's pointer;
the others are drawn by software, which knows where they are. A person at another machine reaches a seat
through the network, by software on both ends: the hardware gives the seat number and the wire and no
more. Tested: step 5. **Unbuilt:** showing the screen to a seat that is not at this machine (G3.md T-CULL
decides what each may see; a second window on the same video memory is the easy case and is not written).

---

## 15. The programs compiled before the machine existed, and what the C was trusted for

The vat, the display, the state worker, the board, the living display and the upgrade binaries were
compiled in the logic against four foreign calls, `jget`, `recv`, `jput`, `emit`, over 64-byte records.
They cannot be recompiled now. They link against four static libraries built from `machine/`
(`machine/link.sh vat|display|ws|board PROGRAM.S OUT`), which keep the C shims' files and behaviour:

| Library | Replaces | `recv` | `emit` |
|---|---|---|---|
| `vat` | `vat_ffi.c` | a line of standard input: op character, decimal argument | a line of text |
| `display` | `display_ffi.c` | raw terminal bytes, at most 58, from sender 255; terminal in raw mode | to 254: bytes to the terminal; others dropped |
| `ws` | `ws_ffi.c` | bytes of standard input, at most 59 | bytes to standard output, not during replay |
| `board` | `board_ffi.c` | a spool message for this vat that its journal does not hold | a spool file, once, by (sender, index) |
| `evat` | `evat_ffi.c` | the board link behind `fficustom` | |

Formats, unchanged: journal `j.<id>` or the named file, 64-byte records, a partial last record cut off at
open; spool `spool/<sender>.<index>`, one write-once file a message, made by writing a temporary file and
linking it. A capture made by the C runs on the Rust and the reverse. Checked on arm64 macOS: the same
inputs to the C-linked and Rust-linked vat, display and worker give byte-identical journals and output
(two processes on one journal, a torn tail, the trace, replay echo, no journal); the board demo's thirty
result lines equal the recorded `DEMO.md`; the living, upgrade, display and vat demos run through with
their teeth.

**What the C was trusted for** (the READMEs' words), and what holds now:

| The C was trusted to | Now |
|---|---|
| "read and append 64-byte journal records durably and in order" | The same code runs over a model disk in `tests/board_faults.rs`; contract of section 3 at 64 bytes, **tested** under kills, loss of power and a full disk. Three things the C did not do, found by that test and done now: the journal's name is made durable when it is created; a journal is synced when opened, because a record a killed process wrote and never synced was otherwise replayed and acted on while a loss of power could still take it back; and before a record acknowledges a message, the spool directory is synced, because a consumed message's name could vanish, and a message from the outside world is never sent again. |
| "atomic spool files (written under a temporary name, then link, never changed)"; deduplication "by sender and index" | Tested (I2, I4 of that test: a vat's spool is exactly its resident's outputs over its journal). |
| "hand terminal input bytes over unchanged", "write the bytes of messages addressed to 254 ... unchanged", raw mode | Unchanged in kind; checked by the byte-identical comparison, not by a model. Trusted. |
| "the single-cursor behaviour the FFI oracle of the theorems assumes" | `oracle::JournalModel` is that oracle; tested. |
| compute "exactly ccJ / ccG from the files it reads" (`living_tool cut`) | Rust (`living_tool`), the same computation; the demo's tooth (a copy without markers) still bites. Not CakeML: below. |
| nothing about a damaged or edited journal ("an edited journal is not detected", worker README item 7) | Unchanged for the 64-byte files, which have no checksum. **Narrowed** for the machine's own logs: section 3, point 4. |

Differences from the C, all on failure paths: the three syncs above; a spool file whose name is not
canonical decimal (`01.2`) is ignored where the C would open the wrong file; the wait between spool scans
starts at 2 ms and grows to the C's 20.

**The tools.** `board_tool` and `living_tool` (inject, screen, surface, pending, settle, journal, spool;
front, cut, screen, inject) are Rust with the same output. `g3 term | flip | replace | missing` replace the
Python the demos used. What stops the cut and the front being ML is not what they compute (prefixes of
files; forwarding bytes) but that the tree has no ML program on the store, input and clock devices yet. On
this machine `cut` is: LIST and GET the journals and spools, compute `ccJ`/`ccG`, PUT the copies; that
program is T-CUT of G3.md and can now be written.

`g3light living DIR` is first light: the living display's 80 x 24 cells drawn as glyphs on the screen
through SPANS, the pointer in pixels mapped to cells and sent to the compositor as terminal mouse reports,
a tone on a click. It is a bridge and says so: the font (5 x 7, `machine/tools/src/font.rs`) and the
mapping are in the bridge, in Rust, where the pixel compositor in ML (peer `desk`) will be.

---

## 16. Tests

`cd machine && cargo test -p g3-core --test <name>`, `cargo test -p g3-host --test links`,
`sh tests/kill9.sh`. Each property test draws its cases from a seeded generator and is run over the number
of seeds shown. A **tooth** is the same test on a deliberately broken machine, which must fail.

| Contract | Test | Faults injected | Seeds | Teeth |
|---|---|---|---|---|
| Vat link, 64-byte (section 15) | `board_faults` | kill of a process inside any file operation (partial write included); loss of power (unsynced data kept, lost or torn; unsynced names kept or lost); full disk; the world's injector killed mid-injection | 600 | no deduplication; `sync` lies; directory `sync` lies; and each of the three added syncs removed in turn |
| Vat link (section 3) | `wide_faults` | the same | 600 | `sync` lies; no sync of the sender's spool before acknowledging; no sync at open |
| The machine as a process | `tests/kill9.sh` | SIGKILL of the real process at random while messages arrive, real files | 2 runs of 40 to 60 messages, 11 to 18 kills | a journal with one byte changed must be refused |
| Video (section 4) | `devices::video_*` | malformed commands (cut short, fields out of range), spans off the screen | 40 x 60 commands | known values for each transfer mode |
| Event queue (section 5) | `devices::event_queue_*` | a consumer too slow to drain it | 200 | |
| Sound (section 7) | `devices::sound_*` | queue overflow, underrun | 50 | tone length and pitch counted |
| Store (section 8) | `devices::store_*` | kill inside any operation; loss of power; full disk | 400 x 120 operations | |
| Parameter memory (section 9) | `devices::parameter_memory_*` | kill; loss of power | 300 | |
| Network (section 10) | `links::*wire*`, `links::frames_*` | a relay that loses, repeats, reorders, damages, truncates and forges (without the key, with another key); garbage on the group | 400 frames | the forgery passes an unkeyed wire |
| Serial (section 11) | `links::a_serial_line_*` | hangup at an arbitrary moment by either end | 20 | |
| Fork, branch, seats, description (sections 13, 14) | `tests/kill9.sh` steps 4 to 6 | none beyond the copy | | the trunk's effects happen, the branch's do not |

What the model disk does not model: a file system that reorders a rename against the data it names, a
drive that acknowledges a flush it did not do, bit rot. Not tested: clock contracts (no test injects a
late or missing retrace); the window and the audio stream (seen to run, not compared with anything); the
network between two hosts; anything on Linux or x86-64.

---

## 17. What is left

**In C.** `deep/vat-eval/replay_ffi.c` (232 lines: records and replays the replies of CakeML's own basis
calls for the REPL image) and the two copies of CakeML's `basis_ffi.c` (upstream's, unmodified). Both are
used only by the x86-64 Linux `Eval` images, which cannot be linked or run while the build boxes are off
limits; `replay_ffi.c` wraps upstream's functions by renaming them in the preprocessor and would be
replaced together with a Rust basis. The Eval vat's own link is Rust already (`machine/link/evat`), built
and called in a test here, **never yet linked into the image**. Dependencies bring C and Objective-C of
their own on some hosts; on macOS the machine links only system frameworks.

**Unbuilt.** Infrared (section 12). The screen for a seat at another machine (section 14). Every HOL
definition in this file. A CakeML program that uses the devices (the first will be `res`'s runtime).

**Rust crates the machine depends on**: `libc`; `blake3` (pure Rust build); `winit` and `softbuffer` (the
window); `cpal` (audio). Tests use nothing else.
