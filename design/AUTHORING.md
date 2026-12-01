# Authoring: using the machine and programming it are one activity

Status: a design. The Python prototype that section 9 describes was removed on 2026-11-30 (no Python in this project; see OPEN.md O32); section 9 stays as a record of what it showed and is to be redone in ML. Nothing here
is built in HOL. Every claim about what is proved names a theorem that exists in the tree; everything else is
marked as missing and listed in section 7. Names for the language and the protocol are those `lang` gave on
the bus for `design/LANGUAGE.md` and `design/PROTOCOL.md` (vat, object, facet, meta facet, `ast`, `code I`,
member, hole, `delegate`, OBJ-LOCAL); names for the whole computer are those `g3` gave for `design/G3.md`
(surface, window, document, view, event, command, clipping). Where this file and those disagree, they win.

The owner asked that LIML surpass a classic iMac G3 as a whole computer, and named "the overall UX and ability
to program-by-mouse-etc from hypercard or stuff like that". This file is that part: what a person with a mouse
does to make a thing, change it while it runs, try a change without risk, look at how it got the way it is,
and hand it to someone else still working.

## 1. What was read

Read for this file, from the sources, not from memory. Copies are in the papers directory under the names
given (add-only).

| Source | Read | File |
|---|---|---|
| Apple/Claris, *HyperCard Script Language Guide: The HyperTalk Language* (1989) | ch. 1-4 (objects, messages, the message-passing hierarchy, the target), `userLevel` | `claris1989-hypercard-script-language-guide` |
| D. Goodman, *The Complete HyperCard Handbook* (1988), with Goodman's interview of Atkinson | the interview; the user-level chapters | `goodman1988-complete-hypercard-handbook` |
| T. Oren, "A Eulogy for HyperCard" (2004; Oren ran Apple's HyperCard CD-ROM work) | all | `oren2004-a-eulogy-for-hypercard` |
| L. Kahney, "HyperCard: What Could Have Been", Wired (2002), quoting Atkinson | the first half | `kahney2002-wired-hypercard-what-could-have-been` |
| W. Cook, "AppleScript", HOPL III (2007) | 4.1 embedding (attachability), 4.3 recording, 7 evaluation | `cook2007-applescript-hopl3` |
| Maloney and Smith, "Directness and Liveness in the Morphic User Interface Construction Environment", UIST 1995 | abstract, introduction, the run and edit mode passage | `maloney-smith1995-directness-liveness-morphic-uist95` |
| Maloney, "An Introduction to Morphic: The Squeak User Interface Framework" (2001) | halos | `maloney2001-introduction-to-morphic-squeak-ui-framework` |
| Smith, Maloney, Ungar, "The Self-4.0 User Interface", OOPSLA 1995 | I-II, and the passage on the lack of a run/edit distinction | `smith-maloney-ungar1995-self-4.0-user-interface-oopsla95` |
| Ungar and Smith, "Self: The Power of Simplicity" (1987) | prototypes | `ungar-smith1987-self-the-power-of-simplicity` |
| diSessa and Abelson, "Boxer: A Reconstructible Computational Medium", CACM 1986 | the two principles, simple programming, the phone book | `disessa-abelson1986-boxer-reconstructible-computational-medium-cacm` |
| Sutherland, *Sketchpad* (1963; Cambridge reprint TR-574) | ch. 5 on the display of abstractions; the passages on instances and masters | `sutherland1963-sketchpad-thesis-ucam-cl-tr-574` |
| Kay and Goldberg, "Personal Dynamic Media" (1977) | the opening sections and the figures' captions | `kay-goldberg1977-personal-dynamic-media` |
| Kay, "A Personal Computer for Children of All Ages" (1972) | fetched, searched, not relied on | `kay1972-a-personal-computer-for-children-of-all-ages` |
| Kay, "Squeak Etoys Authoring & Media" (2005) | the summary, viewers, tiles | `kay2005-squeak-etoys-authoring-and-media-vpri-rn-2005-002` |
| Cypher (ed.), *Watch What I Do* (1993): Kay's foreword, Cypher's introduction | the passages on end-user programming, macros and inferring intent | `cypher1993-watch-what-i-do-intro` |
| Gulwani, "Automating String Processing in Spreadsheets Using Input-Output Examples", POPL 2011 | fetched; used in 5.2 from prior knowledge of the paper, not re-read | `gulwani2011-flashfill-automating-string-processing-popl11` |

Also the owner's papers *A civilization of executable views* (in full) and *Growing fibers and living
membranes* (first half), and in this tree `deep/living`, `deep/living/eval`, `deep/fork`, `deep/upgrade`.

Not read, so not relied on: Smith's *Pygmalion*, Halbert's SmallStar thesis, Lieberman's Tinker, Cypher's
Eager paper (known here only through Cypher's introduction and Cook's account).

## 2. What each got right, what each got wrong

**HyperCard** (Atkinson, 1987).

Right:
- *One kind of thing, everywhere.* A stack is interface, code and data in one file. "The HyperCard environment
  consists of objects connected by a message-passing hierarchy" (Guide, ch. 3): buttons, fields, cards,
  backgrounds, stacks, and nothing else. Oren: "its user interface was simply a reification of the object
  database".
- *The script lives on the thing.* You look at a button, you ask for its script, you change it. No project,
  no build, no separate program text.
- *A path with resting places.* Atkinson to Goodman: "gradually unfolding a path that starts with clicking and
  browsing ... then up to some painting ... then onto cutting and pasting buttons ... in a kind of erector set
  approach. You're really making a program. But you're making it just by cutting and pasting little pieces.
  And then, finally, all the way up to ... programming"; and "There are a number of good strong resting
  points". The five user levels (Browsing, Typing, Painting, Authoring, Scripting) are that path.
- *Copying as the way to make.* New things are made by copying a button that works. Every stack shipped is
  open ("all the code was open for tweaking", Oren).
- *A script can do what a hand can do.* "HyperTalk can do automatically almost everything the user can do
  manually with the mouse and keyboard" (Guide). This is the property recording needs.
- *The message box.* One line, typed, runs now, against what you are looking at. Atkinson: you learn `the
  date` before `put the date into field 3`, and that before "you can get other things to type in these
  commands for you".

Wrong:
- *Modes.* Using and authoring are different tools (browse, button, field) and different levels. With the
  button tool selected a button does not act. The level is a global preference, not a property of what you
  are allowed to touch; "Protect Stack" caps it per stack by a flag.
- *No history.* A change to a card is written to the file as it is made (from memory of the product; not
  in the passages read). There is no earlier state to look
  at, no way to see how a field came to hold what it holds, and trying a change means copying the file first.
- *One machine.* A stack is a file on one disk; two people have two copies that diverge. Atkinson: "I missed
  the mark with HyperCard. I grew up in a box-centric culture at Apple. If I'd grown up in a network-centric
  culture, like Sun, HyperCard might have been the first Web browser." Oren, more exactly: "There was no cut
  line at all between client and server, and creating one was probably impossible in the original code base."
- *Only strings.* "Almost uniquely, every data element in HyperCard was a string" (Oren). Any other structure
  was built out of strings or pushed into compiled XCMDs.
- *A ceiling.* What the language could not do needed an XCMD written in another language with other tools.
  Kay, in the foreword to *Watch What I Do*: "systems like HyperCard offer no more than a pidgin version of
  what is possible on the Macintosh". A stack could not become a peer of the applications beside it.
- *Scripts scattered and the path invisible.* "The binding of code to individual cards and objects within them
  made it easy to create an unmanageable project with code snips splattered all through the stack" (Oren). The
  hierarchy (button, card, background, stack, Home, HyperCard) decides who answers a message, and nothing on
  screen shows it.
- *Scripts with all the authority of the user.* Oren: had it become the web, "we'd be living in an even worse
  malcode Hell".

Why it died, from Oren, who was there: Apple never said what it was for ("Programming and user interface
design tool? Lightweight database ...? Multimedia authoring environment? Apple never answered that question");
it was resisted inside Apple as "competing with our developers"; it was "shunted off to Apple's Claris
spinoff, where it lost in the battle for attention with Filemaker"; and "the code was never even completely
[upgraded] to handle color displays". Those are the business causes. The technical cause is Atkinson's own: it
had no network in it, and the web, which did, took the place it could have had. The design lesson for LIML is
the pair: the thing that let ordinary people build (interface, code and data as one object you point at) was
tied to the thing that capped it (one file, one machine, one user, one moment in time).

**Smalltalk and the Dynabook** (Kay, Goldberg, Ingalls). Right: the computer as a medium whose owner makes the
tools ("Personal Dynamic Media" shows a painting tool "designed and implemented in Smalltalk by a
twelve-year-old girl"), and one language from the top of the system to the bottom, so nothing is behind
glass. Wrong for this purpose: the image belongs to one person on one machine; nothing inside it separates one
thing's authority from another's, so any change can break everything; and until Morphic the code browser and
the thing on the screen were different places.

**Self and Morphic** (Ungar, Smith, Maloney). Right: *no run/edit distinction* ("Physics does not have
distinct run and edit modes, it just keeps right on going"); *directness* (you start changing a thing "by
pointing at their graphical representations directly"); *structural reification* (every visible thing is a
real object you can take apart, "morphs all the way down"); prototypes instead of classes ("Prototypes are
more concrete than classes because they are examples of objects"); and in Squeak the *halo*, "a constellation
of control handles around the morph", raised by a modified click on anything. Wrong: still one image, one
user; a pointed-at object can be changed but its past cannot be seen and a change cannot be tried beside the
original; a mistake in a live object is a mistake in the only copy.

**Boxer** (diSessa, Abelson). Right: *naive realism*, "users should be able to pretend that what they see on
the screen is their computational world in its entirety", so a variable is a box you can see and type into
and that is its input and output; and the *spatial metaphor*, where "inside" is scope. Their phone book is a
box with boxes NAME and NUMBER and one procedure, and "learning how to change the value of a variable is far
more than a trick for the PHONE-BOOK program; it ... allows users to modify any piece of Boxer". Wrong:
everything is text in boxes, so it reads as a program listing; no history, no sharing of a live thing.

**AppleScript: recording and attachability** (Cook). Right: the architecture that makes recording exact, "the
application should be factored into two parts, a GUI and a back end, where the only communication from the
GUI to the back end is via Apple Events ... An application built in this way is inherently recordable"; and
attachability, scripts attached to objects of an application someone else wrote. Wrong, in Cook's own
account: it was a discipline each application had to adopt, and few did ("In 2006 there were 25 recordable
applications"); typing records as `type "H"`, `type "e"`, ... unless the application also posts summaries;
"the ambiguity of object specification" (did the user close the front window, or the window named "Example"?)
has no answer without the user's intent; and of the English-like language, "It is easy to read AppleScript,
but quite hard to write it ... Most people just run scripts — they don't read or write them."

**Programming by demonstration** (Cypher's introduction; Kay's foreword). Right: a macro is a recording, a
program is a recording with the right things made general, and "The main challenge ... is how to infer the
user's intent"; Halbert's "data description" names the problem: one selected subject line could mean this
line, the first four words, any subject beginning with "Re:". Wrong, or unfinished: the system guesses and the
person has to trust or read the guess. Kay's warning stands too: an environment "that does all for them"
leaves people unable to understand their tools; the generalised program must be something the person can
read and correct.

**Sketchpad** (Sutherland). Right: the relations between things are themselves things on the screen. "To
make it possible for a user to manipulate these abstractions, each abstraction must be able to be seen on the
display if desired ... to aim at them with the light pen and, for example, erase them." And masters and
instances: change the master and every instance changes. Wrong for this purpose: an instance "cannot be
changed without changing the master", which is exactly HyperCard's background and card problem with no way
out.

**Etoys** (Kay). Right: every object "reveal[s] its properties and behaviors the same way" (one viewer for
all), and scripts built by dragging tiles so that "syntax is always correct". Wrong: the tile language and
the system's own language are different languages, so the path stops.

## 3. What LIML's substrate changes

| HyperCard had | LIML has, and what follows |
|---|---|
| objects in one file | objects in a document vat that journals every input before acting on it (`host_prog_host_tree`): the past of every object exists and can be replayed |
| a script you edit while nothing runs | code replaced in a running image with requests pending (`deep/upgrade`, `deep/living/eval`): editing is a journalled event like any other |
| "copy the stack first, then try" | fork with outputs to the world held back, both sides usable, one enacted (`fork_refines`, `enact_exact`) |
| one-step undo inside one stack | every input is in a journal, so undo is a property of the system, not of each program |
| a file you copy to a floppy | a capture that continues on another machine, with messages in flight delivered there (`living_capture`, `vat_x64_arm8_resume`) |
| scripts that can do anything the user can | code that holds no references of its own (a script is given the references it may use) and a routing board whose revocations are final (`wire_*`, `living_revoked_stays`) |
| a fixed, invisible message path | delegation along the containment tree as a rule of the language, shown on request |
| strings | typed values that are trees |
| one machine | references to objects in other vats on other machines; a question to one is a pending frame that can be seen, forked and upgraded across |

## 4. The object model

A **stack** is one document: one vat. Everything in it is an object of the language inside that vat. This is
`g3`'s rule (one vat per open document) and it is what makes a stack fork, capture, send and undo as one
thing: a cut of one vat is a prefix of its journal, so sending a stack needs no marker protocol.

| HyperCard | Here | As an object | As a surface |
|---|---|---|---|
| stack | document vat | the root object: the list of backgrounds and cards, the current card, the stack's own handlers | granted one view by the window manager (the window's content) |
| background | an object the cards of one kind delegate to | holds the parts every such card shows, and the handlers they share | draws beneath the card's own parts |
| card | an object | its own parts; for each background field, this card's value; `delegate` = its background | the arrangement of its parts' surfaces inside the stack's view |
| button | a part | state (label, enabled, anything else) and a handler for `press` | one surface, granted by its card or background |
| field | a part | a typed value (text, number, date, list, or a reference to another object), with `get` and `set` | one surface; draws the value |
| script | the object's member table | one handler per selector, each separately replaceable (the unit of upgrade) | shown by the inspector, which is itself a stack |
| message path | `delegate`: part, card, background, stack, the person's home object (another vat), the system | an unhandled selector is forwarded with the same reply slot | drawn as a chain when asked for |
| XCMD | nothing | there is one language to the bottom | |

Points that are not HyperCard's:

- **Going to a card is a rewire.** The stack's view is a surface; "go to card 7" re-grants it to card 7. From
  that moment an update still in flight from the card that was showing is refused. That is not a new
  mechanism: it is what `[ rewire the pad ]` does in `deep/living` today, and the theorem exists
  (`living_rewired_refused_run`). The card that left keeps running and keeps what it is fed, as vat 3 does.
- **Instance and master without the trap.** A card delegates to its background, so a change to the
  background's handler changes every card (Sketchpad's master). A card may also be given its own handler for
  the same selector, which wins for that card (Self's one-of-a-kind object). The inspector shows which of the
  two answers.
- **A field can hold a live thing.** A field whose value is a reference shows the referent's view (a card of
  another person's stack, a clock, a total kept by a resident on another machine). This is the paper's "name
  for a dependency whose future replies may still change the computation", and it is what a wire is (section
  5).
- **Effects on the world go through a gate.** A part that prints, sends mail or pays holds a reference to a
  gate object, the only kind of object that addresses a device. In a fork the gate holds what it is given
  (`living_gate_world`, `living_gate_silent`).
- **The parts bin is a stack.** There is no "New Button" command with a fixed list. New parts are copies of
  parts, from any stack you can see, including the one shipped full of examples.
- **The authoring tools are stacks.** The inspector, the script view and the history strip are parts with
  handlers, in a document vat of their own, holding meta facets of what they inspect. Pointing at the
  inspector opens the inspector. The system is changed by the means it provides.

## 5. Gestures

One modifier, the **author key**, held with the pointer. Without it every event goes to the thing under the
pointer as use. With it, the hit-test result (target reference, surface, point) goes to the inspector and
nothing is delivered to the target (`g3` carries this as one more case of the routing law). It is not a mode:
it lasts as long as the key is down, as Morphic's halo click does. On a one-button mouse with no keyboard, a
long press does the same.

| The person does | The screen shows | Underneath |
|---|---|---|
| author-click a thing | handles around it (move, size, copy, remove, look, script, history, wires, try, record) and its name | hit-test only; the target's journal is unchanged (A1). The prototype does this on a replica of the compositor. |
| author-click again in the same place | the handles move out one level: part, card, background, stack, window | the containment tree read through meta facets |
| drag a handle (move, size) | the thing follows | `Scriptable.set` on geometry, sent to the owner of the surface: one journalled message per change, coalesced at release |
| author-drag a part to somewhere else | a copy | `make` in the destination's container with the source's member table and state; the copy holds none of the source's references unless re-granted |
| author-drag on empty card | a blank part; its `press` handler is a hole | `make` with handler `?what`. Pressing it later parks at the hole and the inspector asks "what should this do? show me" (recording, below) |
| drag from A's wire handle to B | a line from A to B; a list of what B can be asked (`describe`) | a field of A now holds a facet of B restricted to B's public interface: granted by the person, who holds both meta facets. Picking a verb appends `tell b.verb(?arg)` to the handler being edited |
| show wires | every reference a part holds drawn as a line to its referent, lines to other machines leaving the window edge with a label | the object's state read through its meta facet. Removing a line revokes the facet, which is final (`wire_revoked_provider_stays_silent`) |
| press record, do things, press stop; or, afterwards, select a stretch of history and choose "make a script of this" | the things done, as lines | nothing is recorded specially: the journal already holds it. The lines are computed from the stretch (section 5.1) |
| drop a script on a part, or on one of its handlers | the part pulses once | one upgrade record: (object, member replacements, state extension, arms). The document keeps running (section 6) |
| try handle | the window splits: "as it is" and "trying"; both take clicks | fork of the document vat at its current journal prefix; each side's gate holds what it is given (section 6.2) |
| keep or drop, on either side | one window again | enact or drop (`fork_refines`: the world sees one unforked run) |
| drag the stack onto a person | "a copy / the stack itself / share it / a form to fill in" | capture and restore; migration; a facet; a capture with values replaced by holes (section 6.4) |
| undo (a key, a menu, or dragging the history strip left) | the last thing un-happens, in every window it reached | section 6.3 |
| type in the message box | the line runs against the thing last pointed at; its result is shown beside it | a one-line `ast`, checked in the target's vat, run as one segment |

### 5.1 From what you did to a script

A recording is three things in turn.

1. *The journal stretch.* What reached the document: `View` verbs from the window manager (press at a point,
   key) and replies from elsewhere. Exact, and useless to read.
2. *The same stretch as verbs on parts.* Each part's `View` handlers do nothing but translate: a press inside
   a button becomes `press` on itself; keys in a field become one `set` when the field is left. These in-vat
   sends are a function of the journal, so they are recomputed by replaying the stretch with a tap. Nothing
   had to be switched on beforehand, which is why "make a script of what I just did" works after the fact.
   This is Cook's factoring (GUI to back end only through events), here not a discipline an application may
   skip but the only way anything in a document happens; and his `type "H"`, `type "e"` problem is answered
   by taking the field's own `set`, not the keys.
3. *The script.* The verbs as a term of the language, `tell r1.m1(a1); ...; tell rn.mn(an)`, with the literal
   arguments as constants. Code holds no reference literals (`lang`), so each distinct object touched becomes
   a parameter, and the script is shown applied to the objects it was recorded on. That is the editable thing.

The prototype does a reduced version of 1 to 3 on today's display: the stretch is the outside world's spool,
and a press at a cell becomes "press surface 2 at +4,+1" by asking the compositor, as it was at that moment,
where the press went.

### 5.2 Making a recording general

A script that only repeats is a macro. The steps from macro to program, each made by pointing:

- **A constant becomes a blank.** Author-click a value in a script line: "always this / ask each time / take
  it from ...". "Ask each time" turns the literal into a parameter. "Take it from" waits for the person to
  point at a part; the literal becomes `get` of that part. A script with a blank still runs: a strand that
  reaches a hole parks there (the same mechanism as a reply nobody has sent), the blank is shown on the
  screen where the run stopped, and pointing at what goes there continues it.
- **An object becomes a description.** Each parameter was bound to one object in the demonstration. The
  choices form a short ladder: this very one; the part with this name on whatever card is showing; the nth
  part; every part or card where some field satisfies a test. The script view shows the current rung as a
  phrase ("the field `due` of this card").
- **Twice becomes every.** Do the same thing to a second card. The two verb lists are compared; where they
  differ the system looks for one description that yields both values (the least general term covering both:
  different cards, same field name in each). If there is one, it offers "do this for every card where ...".
- **A value becomes a computation.** If a typed constant is a function of things that were on the screen at
  that moment (the journal says exactly what was), offer the function: string programs from examples as in
  Gulwani's paper, ranked, more examples asked for only when two candidates disagree on a card you have.

What LIML adds to the old problem of intent (Cypher: "how to infer the user's intent"; Cook: "the system
cannot pick the correct action without knowing the intent of the user"):

- **Candidates are judged by their consequences, not their text.** For each candidate the system forks the
  stack and runs the candidate there on the cards the person did not demonstrate. Where two candidates give
  different results it shows the two results side by side, and the person points at the one they meant. The
  person never has to read a description to choose it. World effects in those forks are held at gates, so a
  wrong candidate does nothing.
- **Finishing the job is an offer, not an act.** After the second example the system can run the general
  script on all remaining cards in a fork and show the fork. "Like this?" is answered by keep or drop.
- **Every candidate must return the demonstration.** A generalisation applied back to the demonstrated cards
  must reproduce the recorded verbs exactly (A6). This is the papers' law of abstracting and refilling ("a
  fresh hole refilled with its original value recovers the evaluated move"), and its limit is theirs too:
  "There is no canonical inverse to specialization. The constant function 2 and the identity function agree
  at 2." The machine can enumerate and test; choosing belongs to the person inside.
- **A blank can be a question to someone.** "Take it from Ben" makes the constant a request to a resident on
  another machine. That adds a reference the script must be given and a pending frame while it waits, both
  visible, which is the paper's point that replacing a value by a protocol means "declaring who may ask, who
  can answer".

## 6. The four operations, tied to what is proved

### 6.1 Editing a script is a live upgrade

A script is shown as its handler table: one small card per selector, in the order the delegation chain would
try them, with inherited handlers greyed and labelled with where they live. A handler is lines. In each line,
a reference is drawn as a chip; hovering it lights the object on the screen. Beside each line is the last
value it computed (from replay of the last record that ran it), and on a line that asks another object, the
strands waiting there ("2 waiting for Ben's stack since 10:02").

Two ways to change a line, one result. Below the scripting level, edits are structural: pick from what fits
the hole, drag a value in, point at an object. At the scripting level the line is text; it is parsed to an
`ast`. In both cases the `ast` goes to the object's vat, which checks it against the live image and either
installs it or refuses with nothing changed (today's `deep/living/eval`: "Source that does not type-check is
refused ... and nothing changes").

If strands are waiting in the handler being replaced, the check computes what is owed and the inspector
shows it as a short list: for each waiting strand and each new kind of reply, "what should this do when the
answer is a `By n`?". That is `counter_obligation` and `counter_new_case` made a dialog: the new code agrees
with the old on a pending request exactly for the replies the old code could read, and owes one case per
frame for each new constructor. A reply the old code could not read that arrived before the edit is not
lost: the journal holds it and it is handed to the frame at the upgrade (`counter_reply_early`).

What is proved: for the counter and the keeper of `deep/upgrade`, at the level of their HOL functions and of
the compiled replacement binaries (`counter_obligation`, `counter_binaries_agree`, `counter_upgrade_run`),
and when the moment of an edit cannot be observed (`position_free_iff`). `resume_by_replay_eval` covers
resuming a program that compiles code at run time. What is not: the obligation for every object (O11); any
link from source sent at run time to a function a theorem is about; the bytes of the `Eval` image (O31).
Under `lang`'s design (the language machine is one translated HOL turn function, code is state) an edit is
an input to a fixed program, so the first two become theorems about that one function.

### 6.2 Trying a change is a fork

The try handle forks the document. Both sides run; each takes its own clicks; edits made in "trying" are
inputs to that side only. A switch mirrors input, so one click goes to both and the difference in behaviour
is the difference in code. Keep enacts one side: its held outputs are released in the order it made them and
the other side is thrown away.

What is proved (`deep/fork`): whatever is forked, tried and dropped, the outside world sees exactly what one
unforked run on the inputs that really arrived would have shown it (`fork_refines`), nothing from a dropped
side and nothing twice (`fork_exact`, `fork_held_unseen`). If part of the kept side depended on something
that turned out false, exactly the part that did not read it can be kept (`enact_exact`, `enact_join`). A
side cannot enact an answer to a question it is still holding back (`fork_reply_needs_release`), which is the
rule the UI needs when a tried change asks Ben something: the question has to be really sent before a real
answer can be used.

What is missing for authoring (A8): the fork machine takes "real inputs" as given from outside and treats
what a branch consumed as a guess to be compared with them. In try-it, the person's clicks in a side are real
events addressed to that side. The statement wanted is: after keep, the world has seen what an unforked run
would have shown had the person done, in order, what they did before the fork and what they did in the kept
side, and what they did in the dropped side is an input to the fork manager only (in particular it is not
left pending for the kept side to consume later). The trunk also does not run while branches exist
(`fs_run`), so a document that is being tried is not at that moment taking other people's input; a shared
stack needs the open item "speculating while the real system keeps running".

### 6.3 Looking at history is reading the journal

Every object has a history: the document's journal restricted to the messages delivered to it (this needs
OBJ-LOCAL from `lang`: an object's states and sends are a function of the messages delivered to it). The
history handle shows it as a strip of sentences, newest at the right ("Ben pressed `done`", "value 5 from the
feed", "script of `clear` changed by Ada"). Dragging along the strip shows the object, or the whole card, as
it looked after each record. Selecting a value and asking "why" walks back through the records that changed
it, across vats by the (sender, index) every record carries.

From any point on the strip: *branch here* (a fork at that prefix, beside the present, which is AMBITION's
plain meaning of chronoport); *make a script of this stretch* (5.1); *what if this handler had been the new
one from here* (the journal replayed in a fork with the upgrade record placed earlier, the two outcomes side
by side; `position_free_iff` says when the answer must be "no difference", `keeper_position_matters` is the
case where it is not).

Undo is the same machinery pointed backwards (`g3`): every user event enters at one trunk; undoing event *e*
restores, for the vats *e* reached, the cut before it, and replays what came after without it. What that may
keep is what did not read *e*, transitively (the `bad` set of `enact_exact`). What it cannot do is unsend: an
output that depended on *e* and was already released to the world or to a document that is not part of the
undo stops it, and the UI says which ("this was sent to Ben at 10:02") and offers to send a correction
instead.

What is proved: the journal determines the state (`logs_determine`, `host_prog_mrun`); a prefix of one vat's
journal is a state it was in, and any number of replays agree (`crash_refinement`). The prototype's `scrub`
is these two run on the compiled binary. Missing: OBJ-LOCAL; undo (A9, which is O27); and cost, since today
every look at the past replays from the start (O8; `lang` makes dump and load derived per type, so "snapshot
then the rest of the journal equals the whole journal" becomes routine).

### 6.4 Sending a stack is capture and live restore

"Send" is four different operations, which the papers ran together (AMBITION, idea 1) and the gesture must
not. Dropping a stack on a person asks which:

| Choice | What the other person gets | Theorem |
|---|---|---|
| the stack itself | the document moves; every reference to it keeps working (a reference names a vat, not a machine) | resume from the journal on another instruction set (`vat_x64_arm8_resume`); missing: that a cluster in which one vat changed node has the runs of `vatSys` |
| share it | a facet of the same document; two windows on two machines, one journal, no merge | routing and refusal per window (`living_press`, `living_rewired_refused_run`); missing A12 |
| a copy | a new document with the same past, continuing separately | `living_capture` / `marker_copy_restore` for a cut taken while running; missing A10 (a copy under a new identity) |
| a form | a copy with chosen values replaced by blanks for the recipient to fill | missing: the refill law in this tree (A6 is its script-level case) |

For a copy or a form, the send sheet lists the stack's wires, each with three choices: *keep live* (the copy
is granted the same reference; the sender must be allowed to grant it), *freeze* (the last value is put in
its place), *leave blank* (a hole the recipient may connect to a provider of their own). This is the papers'
"sever or interpose on a live dependency", made a checklist. A copy never silently carries the sender's
authority: permissions that may be used once are the open item O28.

## 7. Theorems missing for authoring

Stated before any proof, to be attacked with the four tests of AMBITION. Those that would be textbook or
definitional as written are marked, with what would give them content.

- **A1. Pointing delivers nothing.** For an event with the author modifier, the compositor's state and its
  emitted messages to residents are unchanged, and the (resident, surface, point) it reports to the inspector
  is the one `living_press` would have delivered to. One more case of `lhandle`; routine on its own. Content:
  it is about the compositor that runs, and it is what lets a person explore a stack that pays money.
- **A2. A replica answers for the original.** What one vat emits when replayed alone on a prefix of its
  journal and then given message *m* is what the live vat would emit for *m* at that prefix. An instance of
  `host_prog_mrun`; stated here because the prototype rests on it. Routine.
- **A3. OBJ-LOCAL** (`lang`). Needed for "the history of this button".
- **A4. One door.** No resident, the inspector included, changes a document except by messages its vat
  journals. With A3 this makes "an edit by gesture and the same edit by script are the same upgrade" true for
  the reason one wants: both are the same record. Stated as equality of states it would be definitional; the
  content is confinement (a resident sends only to references it holds; `lang` puts this in the runtime), and
  the theorem should be stated as: for any program in the inspector's place, the document's state is `turn`
  folded over its journal.
- **A5. A recorded script replays to the same state.** For a state *s*, a journal stretch *J* from *s*
  ending in *s'*, and `script_of s J` (5.1): running the script from *s* reaches *s'* with the same outputs.
  And the frame form: from any state that agrees with *s* on the objects bound to the script's parameters,
  it reaches the state that agrees with *s'* on them. The first half is replay determinism plus correctness
  of the lift from `View` verbs to verbs on parts, which is the real obligation (it fails for any part whose
  `View` handler does more than translate). The frame form is the analogue of `respell` and the drafted
  `hrun_frame`. The prototype's control and tooth (section 9) are the experiment for both halves.
- **A6. A generalisation returns its demonstration.** For every candidate *g* offered from demonstrations
  *d1..dk*: *g* instantiated at each *di*'s bindings is the recorded script of *di*. Soundness of the
  generaliser, checked per candidate at run time in the vat rather than proved once of a search procedure.
- **A7. The upgrade obligation for every object** (O11): installing a member replacement in a vat with
  pending frames is accepted exactly when an arm is supplied for each (pending frame, new constructor); an
  accepted install preserves every frame's behaviour on the replies it was written for; no reply is dropped.
- **A8. Try-it** (6.2): fork with inputs addressed to a branch, an edit among them; keep gives the unforked
  run on the kept side's inputs; the dropped side's inputs are consumed by nothing afterwards.
- **A9. Undo** (6.3; O27): removing input *e* from the trunk and keeping everything that did not read it is
  a run of the system on the inputs without *e*, provided no released world output is in the `bad` set of
  *e*; otherwise there is none.
- **A10. A copy under a new identity.** An image restored as a new vat with a renaming of the references it
  was re-granted has the tree of the original under that renaming, and holds no reference that was not
  re-granted. Without the second half it is a textbook renaming lemma.
- **A11. A script cannot hang or half-change its document.** A handler that loops yields at its slice and
  the document keeps answering; a segment that raises leaves no trace (`lang`'s time slices and segment
  atomicity). Needed before a non-programmer's recorded script may be attached to a button.
- **A12. One document, two windows.** A resident drawing through two compositors: each window's frame is the
  composition of the views its board admitted (`living_frame`, twice), and when no message is in flight the
  two show the same value for the same part. Not started: today a resident has one compositor.

## 8. A worked scenario: the chores stack

Ada and Ben share a flat. Ada has never programmed. Each step: what she does, what she sees, what the machine
does.

1. **She opens the parts bin and drags out a stack of blank cards.** A window with one empty card.
   *Underneath:* a new document vat is spawned running the language machine; its journal begins with the
   install of the blank stack's code. The window manager grants it a view.
2. **She author-drags a field from the bin onto the card, twice, and a checkbox.** She clicks the first field
   and types "what"; the second, "who"; the checkbox she labels "done". She holds the author key, clicks the
   card's edge, and on the handles chooses "these belong to every card". *Underneath:* three `make` messages
   and three `set`s; then one message moving the three parts from the card to its background. Six journal
   records. Nothing she did was a different kind of act from typing into a field.
3. **She uses it.** "New card" (a button that came with the blank stack), types "bins", "Ben". Again:
   "hoover", "Ada". *Underneath:* `make card`; each field's keys become one `set` when she leaves it. The
   card objects hold their own values for the background's fields.
4. **She wants a list of what is not done.** She drags out one more card, names it "To do", and author-drags
   a list part onto it. She presses record, goes to "bins", drags the "what" value onto the list, comes back,
   presses stop. The script view shows: *go to card "bins"; put field "what" of this card at the end of list
   "To do"*. She does the same for "hoover". The system offers: "for every card: put field `what` of the card
   at the end of the list?" and shows a second window where the list holds bins, hoover, and a third chore
   she had not shown. She keeps it. *Underneath:* two stretches turned into verb lists (5.1); they differ in
   one object; the least general description is "each card of this background"; the candidate is run in a
   fork (A6 checked on the two demonstrated cards); keep enacts it.
5. **Not the done ones.** She ticks "done" on "hoover"; the list still shows it. She author-clicks the list's
   script, clicks the phrase "every card", and chooses "only where ... ", then points at an unticked
   checkbox. The phrase reads "every card where `done` is off". The list redraws without "hoover".
   *Underneath:* one member replacement on the list part: an upgrade record. The stack did not stop.
6. **She shares it with Ben.** She drags the stack onto Ben's picture and chooses "share it". On Ben's
   machine a window opens showing the same card. *Underneath:* Ben's window manager is given a facet of the
   document (view and fill, not author). The document vat stays where it is; Ben's presses arrive as
   messages and are journalled in the one journal, in the order they arrive.
7. **Ben uses it while Ada changes it.** Ben adds "plants", "Ben". Ada wants each chore to show whose turn is
   next and wires the "who" field to the flat's rota, a small stack on Ben's machine: she drags from the
   field's wire handle to the rota's window and picks "whose turn for ...?". Ben presses "new card" at that
   moment. *Underneath:* Ada's wire is a grant of a facet of the rota to the field; the new card's field asks
   the rota and a frame waits for the reply. Ben's press and Ada's edit are two records in one journal.
8. **She changes the question while an answer is owed.** The rota answers with a name. Ada wants a name and a
   date, so she changes the rota's reply (Ben gave her author access to it). The inspector says: "one card is
   waiting for an answer of the old kind. When the answer has a date: put the date in ... ?" She points at a
   new field, "by". The waiting card gets its name and a date. *Underneath:* the rota's interface grows by a
   constructor; the reply that the old field code could not read is parked, not dropped; installing Ada's new
   field code is accepted because she supplied the one arm owed (A7: `counter_obligation`,
   `counter_reply_early`, generalised).
9. **She wants to try sorting by date and is afraid of breaking the list.** She takes the try handle. Two
   windows: "as it is", "trying". In "trying" she edits the list's script to sort; she ticks a chore done in
   both (mirror on) and watches both lists. In "trying" she also presses "text Ben the list", a button she
   made earlier. Ben's phone does not buzz. *Underneath:* a fork of the document vat; the text is held by the
   branch's gate (`living_gate_silent`).
10. **She keeps it.** One window, sorted. Ben's phone buzzes once. *Underneath:* enact: the held message is
    released (`fork_refines`: exactly what one run with her kept actions would have sent; nothing from the
    dropped side, `fork_exact`).
11. **Something is wrong the next day: "bins" says Ada.** She author-clicks the name, takes the history
    handle and drags back. The strip reads "... the rota answered Ada (after: Ben pressed `swap` on the
    rota)". She sees Ben swapped. *Underneath:* the document's journal filtered to that field; the record's
    sender and index lead to the rota's journal, and there to Ben's press.
12. **She sends a copy to her sister, who wants the same for her house.** She drags the stack to her sister
    and chooses "a form to fill in". The send sheet lists: the chores ("leave blank"), the rota wire ("leave
    blank"), the text gate ("leave blank"). Her sister's machine shows the stack with empty cards and a rota
    field that says "connect me". Her sister makes a rota by copying a part from the bin and wiring it.
    *Underneath:* a capture of the document vat with the chosen values and references replaced by holes,
    restored under a new identity on another machine (and another instruction set if hers is different). The
    sister's copy holds none of Ada's references (A10).
13. **Her sister improves the sorting and sends the list part back.** Ada drops it on her own list and takes
    the try handle first.

Every step is one of four acts: send a verb to a part, replace a member of an object, fork, capture. The
person never leaves the stack to do any of them.

## 9. The prototype: what is real and what is not

`design/proto/card.py`, about 570 lines of Python, on the Mac, against `deep/living` as it runs today (nine
vats of the one compiled program). No new CakeML and no build on a build box: it uses the binaries
`deep/living/build.sh` links from the checked-in assembly. `python3 design/proto/card.py demo` takes about
half a minute and needs no person.

The gesture it shows for real: **point at a thing on the screen and open it; then turn what you did into a
script that still works after the layout changes.**

```
== 2. point at the pad (cell 6,6): the press is given to a replica of the compositor only
(6,6): surface 2 at +4,+1, drawn by vat 3 (counter)
(40,6): surface 2 at +38,+1, drawn by vat 3 (counter)
(70,20): no resident (empty, or a surface the compositor draws itself, or revoked)
    the live counter's journal: 6 records before pointing, 6 after (pointing delivered nothing)
== 3. open it
vat 3: counter, configured [88, 3, 0]
shows now (surface 2):
    |   res 3  clicks 2  fed 0
hears from: the compositor (5), the outside world (1)
talks to:   the compositor (3)
its code (deep/hol/living/livingScript.sml, the function the running bytes were compiled from):
        | RCounter a self c f =>
            if snd = 1 ∧ kind = 1 then rupd cc r1 (RCounter a self (c + 1) f)
            ...
history: 6 records, the last 6:
     3  from the compositor    press on surface 2 at +4,+1
     ...
== 4. scrub its history: the vat binary replays each prefix of the journal in a replica
after record 2 (attached to surface 2 from the compositor):   res 3  clicks 0  fed 0
after record 3 (press on surface 2 at +4,+1 from the compositor):   res 3  clicks 1  fed 0
...
== 5. record: the user presses the pad three times and the feed once
    press surface 2 at +4,+1    # cell 6,6; it went to vat 3 (counter)
    press surface 2 at +5,+1    # cell 7,6; it went to vat 3 (counter)
    press surface 2 at +4,+1    # cell 6,6; it went to vat 3 (counter)
    press surface 3 at +4,+1    # cell 6,10; it went to vat 4 (feed)
== 6. control: a second system given the same input before the recording, then the script
    SAME as the recorded run
== 7. tooth: a third system where the pad has been dragged somewhere else first
    replayed by recorded cells:  pad:   res 3  clicks 2  fed 0
    replayed by surface name:    pad:   res 3  clicks 5  fed 0
    tooth ok: the cell replay missed the moved pad; the named replay found it
```

Real:

- **The answer to "what is under the pointer" is the compiled compositor's.** `point` copies the compositor's
  journal into a scratch directory, lets the same binary replay it there alone, and gives that replica one
  press. Which resident the replica sends the press to is the answer. No Python knows the layout: the release
  is sent at the far corner, and because a release goes to the surface holding the capture with coordinates
  relative to it, the pair of messages gives the surface's origin. `card.py map` asks for every cell and
  draws the result; the note's border shows as a gap in the pad and its transparent hole as pad, as
  `living_press` says. The live system receives nothing (the demo counts the counter's journal before and
  after). This is A1 and A2 as an experiment.
- **The history is the journal.** `open` decodes the resident's own journal and spool: what it was sent and by
  whom, whom it sends to, what it last drew.
- **Scrubbing replays.** `scrub` runs the vat binary on each prefix of the journal in a replica and shows what
  the resident drew then.
- **The recording is not made by the tool.** `script` reads the outside world's spool, which the system keeps
  anyway, for any stretch, after the fact. Each press is named by asking a replica of the compositor *at the
  journal prefix where it consumed that press* where the press went.
- **Replay, with a control and a tooth.** `play` gives the script back to a live system as user input. On a
  system with the same history the result is the same (control). On a system where the pad was dragged away
  first, replay by recorded cells misses and replay by surface name finds the pad (tooth). This is A5's two
  halves, observed once each.

Not real, or missing:

- **No author key.** Pointing is a separate command given coordinates, not a modified click in the running
  front. The compositor has no author case (A1 is unproved and unimplemented).
- **No editing.** "Its code" is a text lookup of the HOL source for the resident's role, not something read
  from the running vat, and nothing here changes code. The gesture "edit the script of what you point at"
  needs the `Eval` vat, which is x86-64 Linux only (`deep/living/eval`): on such a machine the path is
  `card.py point`, then `eval/sendcode.sh DIR 3` with the edited source, and the vat's journal then holds the
  source, which `open` could show as the real code. That is specified, not done.
- **State is what was last drawn**, not the object's typed state; there is no `describe`.
- **Names are surface numbers** (bytes in today's messages), not references, and the ladder of 5.2 has one
  rung (cell to surface-relative point).
- **Replay goes through pixels.** Today a resident takes a press only from the compositor, so `play` finds a
  cell of the named surface and clicks it. In the design a script sends the verb to the object.
- **The recorder and the naming are Python.** By the project's rule logic that decides belongs in HOL and
  CakeML; in the design the recorder is a resident. The Python here reads files, starts the existing binary
  on copies and injects user input; it never writes into a live system's journals or spool except through
  `living_tool inject`.
- **Settling is by timing.** A replica is judged to have finished replaying when it has emitted nothing for a
  quarter of a second.
- **Cost.** Every question replays the journal from the start, and a vat looks through its whole spool for
  each message, so `map` (1,920 probes) is sent in eight batches. Fine for a demonstration, not for a
  pointer that moves.

Found false while doing it:

1. *"To record, you must first press record."* Not on a machine that journals its input: the recording is
   already there, and what is new is only how to read it.
2. *"The inspector needs the layout from the compositor."* It needs only the compositor's routing: a press
   and a far-corner release give surface, resident and origin.
3. *"A recorded click is a script."* The tooth: after one drag it does something else. A recording is a
   script only once its points are replaced by descriptions, and then it must be shown to be the same thing
   on the original (A5, A6).

## 10. What this needs from the other designs

From `lang` (agreed on the bus): `ast` with typed holes as a datatype of the language; a program with holes
runs and parks; member tables with one handler per selector and install per object; `delegate` as a language
rule with the reply slot passed on; no reference literals in code; the meta facet listing source, state and
pending frames; OBJ-LOCAL; time slices and segment atomicity.

From `g3` (agreed): the author case in the routing law; `Scriptable` and `describe` on every document;
system-wide undo at one trunk; a published menu as data, so a recorded menu pick is a verb like any other.

Still open between the three: whether a shared stack is one vat with two windows (here) or two vats that
merge (AMBITION idea 3 has no merge yet); what a user's "home" object is and which vat holds it; whether
user levels are attenuations of the meta facet only (here) or also a setting.

## 11. User levels

HyperCard's five levels were a preference that hid menus. Here a level is which facet of a stack a person
holds, so it is per stack, per person, and enforced by the vat, and "protect this stack" is handing someone
a weaker facet.

| Level | Holds | Can | Resting place |
|---|---|---|---|
| 1 Use | `View` | click, type where a field allows it | everything works; nothing can be broken |
| 2 Arrange | + geometry and appearance verbs | move, size, copy, remove, paint, make from the bin | "I made it look right" |
| 3 Wire and record | + make, wire, record, attach, try | build by example; never see a line unless asked | "I made it do something" |
| 4 Read and adjust | + the script view, structural edits | change a phrase by pointing, fill holes, answer owed cases | "I changed what it does" |
| 5 Write | + text | type handlers | the whole language |

Three things carry a person up without a manual. Every gesture at levels 2 and 3 shows its line as it is made
(a strip at the bottom of the window: "you did: set `done` of this card to on"), so the language is learned
by reading what one's own hands did; Cook reports recording was valued for exactly this, and it is Atkinson's
message-box progression. The inspector is a stack, so the tools are open to the same pointing. And nothing is
at risk: any level can take the try handle first, and undo reaches everything that did not leave the machine.
