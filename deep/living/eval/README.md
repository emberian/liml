# A resident whose code is changed inside its running process

Vat 3 of the living display (the counter on the pad) runs as CakeML's read-eval-print loop. While the
display runs and someone clicks, new CakeML source for the counter is sent to vat 3 as ordinary messages;
the REPL inside that process parses, type-checks and compiles it with its own compiler and installs the
machine code with `Eval`; the next message is handled by the new code. No process is restarted, no second
binary exists, nothing is linked ahead. The compositor, the wiring, the other eight vats and the person at
the terminal see only the new behaviour. A capture taken with `ctrl-\` while this happens, restored live on
another machine, re-reads vat 3's journal there, compiles the same source again at the same point, and
continues with the new behaviour.

## How the vat is built

- `vat_boot.cml`: the vat's start-up source, read by the REPL from standard input. `Vat.next` becomes the
  REPL's input function (`Repl.readNextString`, which upstream's REPL lets a program replace). It reads the
  journal (`jget`) while it has records, then takes messages from the spool (`recv`) and journals each
  (`jput`) before acting on it: the host construction's discipline. A message from the outside world of
  kind 30 carries up to 56 bytes of source, kind 31 ends it; `Vat.next` then hands the source to the REPL.
  Every other message goes to `!Vat.turn`. The colour rule of the living display is kept: the vat's colour
  is the highest it has read, every message it emits carries it. The counter itself (`structure Counter`)
  speaks lturn's counter messages.
- `twos.cml`: new code for the counter: it counts by twos, and a new button `[0]` at the left of the pad
  sets the count to zero. It reads and keeps the counter's state (the refs of `Counter`) and assigns its turn
  function to `Vat.turn`.
- `evat_ffi.c` (trusted, about 60 lines): the board transport (`../../screenshot/board/board_ffi.c`,
  included unchanged) behind the one foreign function the REPL's compiled code can call that the basis does
  not use, `custom`. It decides nothing about any message.
- `build.sh CAKE_DIR`: links the CakeML release's `cake.S` (v3400, SHA-256 `c65d0b9f…`), its `basis_ffi.c`
  (with `custom` renamed away) and `evat_ffi.c`. x86-64 Linux only: CakeML supports `Eval` on x64 only.
- `sendcode.sh DIR VAT [FILE]`: sends source (a file, or what you type or paste, ended by ctrl-D) as kind
  30/31 messages from the outside world.

## Run it

On an x86-64 Linux machine with the CakeML release unpacked in `CAKE_DIR`:

```sh
cd deep/living && ./build.sh && eval/build.sh CAKE_DIR      # bin/ and eval/bin/evat
export VAT_BIN_3=$PWD/eval/bin/evat BOARD_TOOL=$PWD/bin/board_tool
./living.sh fresh /tmp/ld && ./living.sh front /tmp/ld     # the display; click the pad
eval/sendcode.sh /tmp/ld 3 eval/twos.cml                    # from a second terminal, while clicking
eval/sendcode.sh /tmp/ld 3                                  # or type / paste source, then ctrl-D
```

The pad changes to `[0] by 2  clicks …` and counts by twos; `[0]` zeroes it. Source that does not
type-check is refused by the REPL (its message is in `/tmp/ld/vat.3.log`) and nothing changes. `ctrl-\`
captures; carry it with `living.sh pack`/`unpack`, `restore`, `start` (with `VAT_BIN_3` set) as in
`../README.md`.

`eval/demo.sh CAKE_DIR [WORK]` does it without a person; `eval/demo.sh CAKE_DIR WORK restore CAP.tar` is the
restore half on another machine. Recorded 2026-11-30, the system on one x86-64 server, the live restore on a
second x86-64 machine:

```
== 1. the living display; vat 3 is CakeML's REPL running vat_boot.cml; two presses on the pad
    res 3  clicks 2  fed 0
== 2. a user process keeps clicking; meanwhile new source for vat 3 is sent as messages
sent 1232 bytes of source to vat 3
-- the capture, taken while the clicks go on (the front's ctrl-\ runs the same tool):
cut: 17 messages in flight in the cut
-- the REPL's own words on compiling it (vat 3's standard output):
> # > val Counter2.label = <fun>: unit -> string
val Counter2.turn = <fun>: int list -> int list list
-- after the clicker's 30 presses: counted by ones before the source arrived, by twos after
  [0] by 2  clicks 55  fed 0
-- a press on the new button [0]:
  [0] by 2  clicks 0  fed 0
== 3. tooth: the same capture with one byte of the sent source changed in vat 3's journal
vat 3: replay diverged: message (3,11) in the spool is not what this journal produces

-- restored on the second machine, no input yet:
  [0] by 2  clicks 41  fed 0
-- what the counter's REPL compiled while re-reading its journal here:
> # > val Counter2.label = <fun>: unit -> string
val Counter2.turn = <fun>: int list -> int list list
-- two presses on the pad:
  [0] by 2  clicks 45  fed 0
-- a press on [0]:
  [0] by 2  clicks 0  fed 0
```

The restore counted 41 before any new input: the clicks in flight at the cut were delivered on the second
machine and handled by the code compiled there from the journal. The tooth changes `+ 2` to `+ 3` in the
source as recorded in the copied journal: the second machine compiles that, its re-emitted messages differ
from the spool, and the transport stops it.

## What is proved, and what is assumed

Nothing new is proved about this vat. What applies, and what it leaves assumed:

- `resume_by_replay_eval` (`../../hol/evalc`) holds for any program with `Eval`: if machines A and B both
  run the compiled program (`loaded_eval`), the program never fails, and B is given the replies A was given,
  B reaches the residual A's run reached. For this vat, the program is the REPL, and B is given A's replies
  when: the journal gives B the records A consumed, B has the same three start-up files (the REPL's
  `config_enc_str.txt` and `repl_boot.cml`, and `vat_boot.cml`), and no interrupt signal arrives. That
  argument about the replies is the trust in `evat_ffi.c`, `board_ffi.c` and the files; no theorem states it.
- Hypotheses of that theorem that are NOT established for the bytes that run:
  1. `loaded_eval`: the compile theorem for the REPL at the pinned commit is upstream's in-logic bootstrap
     (`x64BootstrapTheory`), which has not finished (O31: it needs about 70G to itself).
  2. The bytes that run are the v3400 release's `cake.S`, a different compiler commit from the pin: even
     with the bootstrap built, no theorem names these bytes. This is the one hypothesis the route rests on.
  3. Never fails: upstream proves it for the REPL in an FFI model without the `poll_sigint` call the REPL
     makes (O31); for this vat, the source sent at run time is type-checked by the REPL before `Eval`.
- Not met from the brief: the Eval-hosting program is not on the host construction (`../../hol/host`
  takes a fixed HOL turn; here the turn changes), so `host_painted` and `living_capture` do not cover vat 3
  as theorems, although the vat follows the colour rule and the capture works in the run above. It is not
  compiled in the logic (an in-logic compile of any program containing the compiler is the bootstrap). There
  is no arm8 version: CakeML's `Eval` is x64 only. `counter_obligation` and the pending-reply theorems of
  `../../hol/upgrade` are about HOL functions; nothing relates the source in `twos.cml` to them.

## Open

The theorem for this vat needs, in order: the bootstrap's compile theorem (memory), a statement that the
vat's replies on restore are the recorded ones (a model of the start-up files and `evat_ffi.c`), and a link
from source sent at run time to a HOL function (for example: the source sent is the translator's output for
that function, and the REPL's `Eval` of it yields a closure refining it), which is where
`counter_obligation` would be restated for the installed closure.
