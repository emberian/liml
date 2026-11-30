(*
  Two residents of the living display that are upgraded while in use.

  The counter (vat 3) shows " [ +1 ] [ reset ]  n = 12  asking keeper".  A press on a
  button does not act at once: the counter asks the keeper (vat 7) for
  permission and WAITS.  Its state holds the pending request: the request
  number and what it will do with the answer (the frame kont, KAdd or
  KReset).  The keeper's reply is decoded to a reply datatype and the
  pending frame is applied to it.

    version 1   replies  No1 | Yes1
    version 2   replies  No | Yes | By num      (a new constructor)

  Version 2's state has one more field (the step of the last By), so the
  migration is not the identity.  The keeper's version 1 answers Yes to
  everything; its version 2 answers By 2 to an addition: a behaviour
  change, so after both upgrades the counter counts by twos.

  Messages (sender or destination, kind, arguments), as the living display
  numbers them:
    compositor 1 -> counter   5 attach [sid; epoch; birth; ...]
                              1 press  [sid; epoch; birth; x; y; button]
    counter -> compositor 1   2 update [sid; epoch; birth; cursor; colour;
                                        n; glyphs]
    feed 4 -> counter         8 value  [v]
    counter -> keeper 7       21 request [q; kont code]
    keeper -> asker           22 reply   [q; tag; argument]
    usr 255 -> any            20 upgrade

  Theorems:
    c1_ignores_new          the old counter ignores a By reply (it cannot
                            read it): it keeps waiting
    counter_conservative    the new counter, through the migration,
                            simulates the old one at every state the old
                            one reaches, on every message but the By
                            replies: so (position_free_iff) where the
                            upgrade sits in the journal cannot be seen
    counter_obligation      at a pending request, the new code agrees with
                            the old exactly on the replies whose tag is not
                            the new one (T5(c)): what the old continuation
                            owes is ans2 k (By m), one case per frame
    counter_reply_early     a By reply that reached the counter before its
                            upgrade is given to the pending frame at the
                            upgrade; the binary without the kept records
                            (the lax twin) loses it and waits for ever
    keeper_position_matters the keeper's upgrade is not conservative, so
                            the position of its upgrade record is
                            observable: recorded after a request it answered
                            with new code, the replay answers with old code
*)
Theory residents
Ancestors
  upgrade display
Libs
  preamble

val lbl = rhs o concl o EVAL o Term;

Datatype:
  kont = KAdd | KReset
End

Datatype:
  reply1 = No1 | Yes1
End

Datatype:
  reply = No | Yes | By num
End

Definition inj_def:
  inj No1 = No ∧ inj Yes1 = Yes
End

Definition dec1_def:
  dec1 (tag:num) (a:num) =
    if tag = 0 then SOME No1 else if tag = 1 then SOME Yes1 else NONE
End

Definition dec2_def:
  dec2 (tag:num) (a:num) =
    case dec1 tag a of
      SOME r => SOME (inj r)
    | NONE => if tag = 2 then SOME (By a) else NONE
End

Datatype:
  cst = <| n : num; cur : num; sid : num; ep : num; bi : num;
           wait : (num # kont) option; next : num; note : num; ext : 'e |>
End

Definition kcode_def:
  kcode KAdd = 0n ∧ kcode KReset = 1n
End

Definition lbl_buttons_def:
  lbl_buttons = ^(lbl `MAP ORD " [ +1 ] [ reset ]  n = "`)
End
Definition lbl_asking_def:
  lbl_asking = ^(lbl `MAP ORD "  asking keeper"`)
End
Definition lbl_refused_def:
  lbl_refused = ^(lbl `MAP ORD "  refused"`)
End
Definition lbl_by_def:
  lbl_by = ^(lbl `MAP ORD "  by "`)
End

Definition status1_def:
  status1 (s:'e cst) =
    if s.note = 1 then lbl_asking else if s.note = 2 then lbl_refused else []
End

Definition view1_def:
  view1 (s:unit cst) = lbl_buttons ++ digits s.n ++ status1 s
End

Definition view2_def:
  view2 (s:num cst) =
    lbl_buttons ++ digits s.n ++
    (if s.note = 3 then lbl_by ++ digits s.ext else status1 s)
End

(* the living display's update: surface, epoch, birth, a three-byte cursor,
   and the value [colour; rows separated by 10], at most 50 bytes *)
Definition cupd_def:
  cupd (view : 'e cst -> num list) (s:'e cst) =
    let v = TAKE 50 ([24; 10] ++ view s ++ [10]) in
      (1n, 2n, [s.sid; s.ep; s.bi; s.cur MOD 256; (s.cur DIV 256) MOD 256;
                (s.cur DIV 65536) MOD 256; LENGTH v] ++ v)
End

Definition ans1_def:
  ans1 KAdd Yes1 (s:unit cst) = s with <| n := s.n + 1; note := 0 |> ∧
  ans1 KReset Yes1 s = s with <| n := 0; note := 0 |> ∧
  ans1 k No1 s = s with note := 2
End

Definition ans2_def:
  ans2 KAdd Yes (s:num cst) = s with <| n := s.n + 1; note := 0 |> ∧
  ans2 KReset Yes s = s with <| n := 0; note := 0 |> ∧
  ans2 k No s = s with note := 2 ∧
  ans2 KAdd (By m) s = s with <| n := s.n + m; note := 3; ext := m |> ∧
  ans2 KReset (By m) s = s with <| n := m; note := 3; ext := m |>
End

(* the counter, for a decoder, an answer function and a view *)
Definition cstep_def:
  cstep dec ans view (s:'e cst) ((snd:num), (kind:num), (args:num list)) =
    if snd = 1 ∧ kind = 5 then
      (case args of
         sid::ep::bi::_ =>
           let s1 = s with <| sid := sid; ep := ep; bi := bi;
                              cur := s.cur + 1 |> in
             (s1, [cupd view s1])
       | _ => (s, []))
    else if snd = 1 ∧ kind = 1 then
      (case args of
         sid::ep::bi::x::_ =>
           if s.wait = NONE ∧ x < 17 then
             let k = (if x < 8 then KAdd else KReset) in
             let s1 = s with <| sid := sid; ep := ep; bi := bi;
                                wait := SOME (s.next, k);
                                next := (s.next + 1) MOD 256; note := 1;
                                cur := s.cur + 1 |> in
               (s1, [(7n, 21n, [s.next; kcode k]); cupd view s1])
           else (s, [])
       | _ => (s, []))
    else if snd = 4 ∧ kind = 8 then
      (case args of
         v::_ => let s1 = s with <| n := s.n + v; cur := s.cur + 1 |> in
                   (s1, [cupd view s1])
       | _ => (s, []))
    else if snd = 7 ∧ kind = 22 then
      (case args of
         q::tag::a::_ =>
           (case s.wait of
              SOME (q', k) =>
                if q = q' then
                  (case dec tag a of
                     SOME rp =>
                       let s1 = (ans k rp s) with <| wait := NONE;
                                                     cur := s.cur + 1 |> in
                         (s1, [cupd view s1])
                   | NONE => (s, []))
                else (s, [])
            | NONE => (s, []))
       | _ => (s, []))
    else (s, [])
End

Definition c1_def:
  c1 = cstep dec1 ans1 view1
End

Definition c2_def:
  c2 = cstep dec2 ans2 view2
End

Definition cinit_def:
  cinit : unit cst =
    <| n := 0; cur := 0; sid := 0; ep := 0; bi := 0; wait := NONE;
       next := 0; note := 0; ext := () |>
End

Definition cmig_def:
  cmig (s:unit cst) : num cst =
    <| n := s.n; cur := s.cur; sid := s.sid; ep := s.ep; bi := s.bi;
       wait := s.wait; next := s.next; note := s.note; ext := 0 |>
End

Definition isup_def:
  isup ((snd:num), (kind:num), (args:num list)) ⇔ snd = 255 ∧ kind = 20
End

(* the records the new counter wants although the old one cannot read them *)
Definition ckeep_def:
  ckeep ((snd:num), (kind:num), (args:num list)) ⇔
    snd = 7 ∧ kind = 22 ∧ (case args of _::tag::_ => tag = 2 | _ => F)
End

(* the upgraded counter's turn, and its lax twin that keeps nothing *)
Definition cup_def:
  cup = vturn c1 c2 cmig isup ckeep
End

Definition cup_lax_def:
  cup_lax = vturn c1 c2 cmig isup (λm. F)
End

(* ---------- the keeper ---------- *)

Datatype:
  kst = <| answered : num |>
End

Definition kinit_def:
  kinit = <| answered := 0 |>
End

Definition kstep1_def:
  kstep1 (s:kst) ((snd:num), (kind:num), (args:num list)) =
    if kind = 21 then
      (case args of
         q::kc::_ => (s with answered := s.answered + 1,
                      [(snd, 22n, [q; 1; 0])])
       | _ => (s, []))
    else (s, [])
End

Definition kstep2_def:
  kstep2 (s:kst) ((snd:num), (kind:num), (args:num list)) =
    if kind = 21 then
      (case args of
         q::kc::_ => (s with answered := s.answered + 1,
                      [(snd, 22n, if kc = 0 then [q; 2; 2] else [q; 1; 0])])
       | _ => (s, []))
    else (s, [])
End

Definition kup_def:
  kup = vturn kstep1 kstep2 I isup (λm. F)
End

(* ---------- the counter ---------- *)

Theorem c1_ignores_new:
  ckeep m ⇒ c1 s m = (s, [])
Proof
  PairCases_on `m` >> rw[ckeep_def, c1_def, cstep_def] >>
  every_case_tac >> gvs[dec1_def]
QED

Theorem c1_note:
  s.note < 3 ⇒ (FST (c1 s m)).note < 3
Proof
  PairCases_on `m` >> rw[c1_def, cstep_def] >>
  every_case_tac >> gvs[] >>
  rename1 `ans1 kk rr` >> Cases_on `kk` >> Cases_on `rr` >> simp[ans1_def]
QED

Theorem c1_feed_note:
  ∀J s. s.note < 3 ⇒ (FST (feed c1 s J)).note < 3
Proof
  Induct >> simp[feed_def] >> rpt strip_tac >>
  Cases_on `c1 s h` >> simp[] >>
  Cases_on `feed c1 q J` >> simp[] >>
  `q.note < 3` by metis_tac[c1_note, FST] >>
  metis_tac[FST]
QED

Theorem view2_cmig:
  s.note < 3 ⇒ view2 (cmig s) = view1 s
Proof
  rw[view2_def, view1_def, cmig_def, status1_def]
QED

Theorem ans2_inj:
  ans2 k (inj r) (cmig s) = cmig (ans1 k r s)
Proof
  Cases_on `k` >> Cases_on `r` >>
  simp[ans1_def, ans2_def, inj_def, cmig_def]
QED

Theorem ans1_note:
  (ans1 k r s).note < 3
Proof
  Cases_on `k` >> Cases_on `r` >> simp[ans1_def]
QED

Theorem c2_cmig:
  s.note < 3 ∧ ¬ckeep m ⇒
  c2 (cmig s) m = (cmig (FST (c1 s m)), SND (c1 s m))
Proof
  PairCases_on `m` >> rw[ckeep_def, c1_def, c2_def, cstep_def] >>
  gvs[cmig_def] >>
  every_case_tac >> gvs[dec1_def, dec2_def] >>
  gvs[cupd_def, view1_def, view2_def, status1_def] >>
  rename1 `ans1 kk rr` >> Cases_on `kk` >> Cases_on `rr` >>
  gvs[ans1_def, ans2_def, inj_def, cupd_def, view1_def, view2_def, status1_def]
QED

(* the new counter simulates the old one through the migration on every
   message but the By replies, at every state the old one reaches *)
Theorem counter_conservative:
  simulates c1 c2 cmig (λm. ¬isup m ∧ ¬ckeep m) cinit
Proof
  rw[simulates_def] >> irule c2_cmig >> simp[] >>
  irule c1_feed_note >> simp[cinit_def]
QED

(* so the position of the counter's upgrade record cannot be observed on
   journals without By replies *)
Theorem counter_position_free:
  EVERY (λm. ¬isup m ∧ ¬ckeep m) (J1 ++ J2) ⇒
  feed cup (Old cinit []) (J1 ++ (255,20,[]) :: J2) =
  feed cup (Old cinit []) ((255,20,[]) :: J1 ++ J2)
Proof
  strip_tac >> simp[cup_def] >> irule (SRULE [] position_free) >>
  gvs[counter_conservative, isup_def]
QED

(* at a pending request the new code agrees with the old exactly on the
   replies whose tag is not the new one *)
Theorem counter_obligation:
  s.note < 3 ∧ s.wait = SOME (q,k) ⇒
  (c2 (cmig s) (7,22,q::tag::a::rest) =
     (cmig (FST (c1 s (7,22,q::tag::a::rest))),
      SND (c1 s (7,22,q::tag::a::rest))) ⇔
   tag ≠ 2)
Proof
  strip_tac >> eq_tac
  >- (rpt strip_tac >> gvs[c1_def, c2_def, cstep_def, dec1_def, dec2_def,
                          cmig_def])
  >- (strip_tac >> irule c2_cmig >> simp[ckeep_def])
QED

(* and what the old continuation is given for the new case *)
Theorem counter_new_case:
  s.wait = SOME (q,k) ⇒
  c2 (cmig s) (7,22,q::2::a::rest) =
    ((ans2 k (By a) (cmig s)) with <| wait := NONE; cur := s.cur + 1 |>,
     [cupd view2
        ((ans2 k (By a) (cmig s)) with <| wait := NONE; cur := s.cur + 1 |>)])
Proof
  rw[c2_def, cstep_def, cmig_def, dec2_def, dec1_def]
QED

(* a kept record arrives before the upgrade: the upgraded counter runs as
   on the schedule in which it arrives just after the upgrade *)
Theorem counter_kept:
  EVERY (λm. ¬isup m) J1 ⇒
  feed cup (Old s []) (J1 ++ (255,20,[]) :: J2) =
  feed cup (Old s [])
    (FILTER (λm. ¬ckeep m) J1 ++ (255,20,[]) :: (FILTER ckeep J1 ++ J2))
Proof
  strip_tac >> simp[cup_def] >> irule vturn_kept >>
  simp[isup_def] >> metis_tac[c1_ignores_new]
QED

(* The keeper, upgraded first, answers a pending addition with By a.  The
   old counter cannot read it and keeps waiting.  At its own upgrade the
   counter gives the reply to the pending frame; the lax twin, which does
   not keep the records the old code could not read, has lost it. *)
Theorem counter_reply_early:
  s.wait = SOME (q,k) ⇒
  FST (feed cup (Old s []) [(7,22,[q;2;a]); (255,20,[])]) =
    New ((ans2 k (By a) (cmig s)) with <| wait := NONE; cur := s.cur + 1 |>) ∧
  FST (feed cup_lax (Old s []) [(7,22,[q;2;a]); (255,20,[])]) = New (cmig s) ∧
  (cmig s).wait = SOME (q,k)
Proof
  strip_tac >>
  `c1 s (7,22,[q;2;a]) = (s,[])` by simp[c1_ignores_new, ckeep_def] >>
  `c2 (cmig s) (7,22,[q;2;a]) =
     ((ans2 k (By a) (cmig s)) with <| wait := NONE; cur := s.cur + 1 |>,
      [cupd view2
         ((ans2 k (By a) (cmig s)) with <| wait := NONE; cur := s.cur + 1 |>)])`
    by (irule (Q.INST [`rest` |-> `[]`] counter_new_case) >> simp[]) >>
  simp[cup_def, cup_lax_def, feed_def, vturn_def, isup_def, ckeep_def] >>
  simp[cmig_def]
QED

(* ---------- the keeper ---------- *)

Theorem keeper_not_conservative:
  ¬simulates kstep1 kstep2 I (λm. ¬isup m) kinit
Proof
  simp[simulates_def] >>
  qexistsl_tac [`[]`,`(3,21,[0;0])`] >>
  simp[feed_def, kstep1_def, kstep2_def, isup_def]
QED

(* where the keeper's upgrade sits in its journal can be seen: a request
   answered by the new code, with the upgrade recorded after it, is
   answered by the old code on replay *)
Theorem keeper_position_matters:
  feed kup (Old kinit []) [(3,21,[0;0]); (255,20,[])] ≠
  feed kup (Old kinit []) [(255,20,[]); (3,21,[0;0])]
Proof
  simp[kup_def, feed_def, vturn_def, kstep1_def, kstep2_def, isup_def,
       kinit_def]
QED

(* and the new code alone does not replay the old keeper's journal: the
   hypothesis of the first run's upgrade_then_cut fails for it *)
Theorem keeper_unrecorded:
  feed kstep2 kinit [(3,21,[0;0])] ≠ feed kstep1 kinit [(3,21,[0;0])]
Proof
  simp[feed_def, kstep1_def, kstep2_def]
QED
