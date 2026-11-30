(*
  Changing a vat's code while it is in use.

  A vat's code is a turn function t : 's -> 'm -> 's # 'o list, folded over
  its journal (vatHost).  An upgrade from t1 to t2 is a new binary whose
  turn is

    vturn t1 t2 mig isup keep

  It keeps t1, so it can read the part of the journal the old binary wrote;
  the upgrade itself is an ordinary journal record (isup), and from that
  record on the vat runs t2 from the migrated state mig s.  The old process
  can be stopped at any point: the crash refinement (vatNode) makes the end
  of the journal a turn boundary, and the new binary started on the journal
  replays it with t1.

  `keep` names the records the new code wants to see although the old code
  could not read them (a reply with a case the old code does not have).
  While running t1 the new binary collects them, and at the upgrade it
  hands them to t2.  The old binary did not do this; the new binary can,
  because the journal holds every record the old one was given.

  Theorems:
    vturn_run          the run across an upgrade: old code on the journal
                       before it, then new code on the kept records of
                       that part followed by the rest
    vturn_kept         if the old code ignores kept records, the run is
                       the run of the schedule in which each of them
                       arrives just after the upgrade (a schedule the
                       message system permits: delivery reorders freely)
    vturn_old          on a journal with no upgrade the new binary does
                       what the old binary did
    position_free_iff  the upgrade's position in the journal cannot be
                       observed (state and every output) exactly when the
                       new code simulates the old through the migration
                       at every state the old code reaches
*)
Theory upgrade
Ancestors
  list rich_list
Libs
  preamble

(* a turn function folded over a list of inputs *)
Definition feed_def:
  feed t s [] = (s, []) ∧
  feed t s (m::ms) =
    let (s1,o1) = t s m in
    let (s2,o2) = feed t s1 ms in (s2, o1 ++ o2)
End

Theorem feed_append:
  ∀A s. feed t s (A ++ B) =
        (FST (feed t (FST (feed t s A)) B),
         SND (feed t s A) ++ SND (feed t (FST (feed t s A)) B))
Proof
  Induct >> simp[feed_def] >> rw[] >>
  rpt (pairarg_tac >> gvs[])
QED

Theorem feed_snoc:
  feed t s (A ++ [m]) =
    (FST (t (FST (feed t s A)) m),
     SND (feed t s A) ++ SND (t (FST (feed t s A)) m))
Proof
  simp[feed_append, feed_def] >> rpt (pairarg_tac >> gvs[])
QED

(* the state of a vat whose binary carries old and new code *)
Datatype:
  vst = Old 'a ('m list) | New 'b
End

Definition vturn_def:
  vturn t1 t2 mig isup keep (Old s pk) m =
    (if isup m then
       let (s2,os) = feed t2 (mig s) pk in (New s2, os)
     else
       let (s1,os) = t1 s m in
         (Old s1 (if keep m then pk ++ [m] else pk), os)) ∧
  vturn t1 t2 mig isup keep (New s) m =
    let (s1,os) = t2 s m in (New s1, os)
End

Theorem vturn_old:
  ∀J s pk.
    EVERY (λm. ¬isup m) J ⇒
    feed (vturn t1 t2 mig isup keep) (Old s pk) J =
      (Old (FST (feed t1 s J)) (pk ++ FILTER keep J), SND (feed t1 s J))
Proof
  Induct >> simp[feed_def, vturn_def] >> rw[] >>
  rpt (pairarg_tac >> gvs[]) >> first_x_assum drule >> simp[]
QED

Theorem vturn_new:
  ∀J s.
    feed (vturn t1 t2 mig isup keep) (New s) J =
      (New (FST (feed t2 s J)), SND (feed t2 s J))
Proof
  Induct >> simp[feed_def, vturn_def] >> rw[] >>
  rpt (pairarg_tac >> gvs[])
QED

(* the run across an upgrade *)
Theorem vturn_run:
  EVERY (λm. ¬isup m) J1 ∧ isup u ⇒
  feed (vturn t1 t2 mig isup keep) (Old s []) (J1 ++ u :: J2) =
    (New (FST (feed t2 (mig (FST (feed t1 s J1))) (FILTER keep J1 ++ J2))),
     SND (feed t1 s J1) ++
     SND (feed t2 (mig (FST (feed t1 s J1))) (FILTER keep J1 ++ J2)))
Proof
  strip_tac >>
  simp[feed_append, vturn_old] >>
  Cases_on `feed t2 (mig (FST (feed t1 s J1))) (FILTER keep J1)` >>
  simp[feed_def, vturn_def, vturn_new, feed_append]
QED

(* records the old code ignores are no-ops for it *)
Theorem feed_ignored:
  (∀s m. keep m ⇒ t1 s m = (s, [])) ⇒
  ∀J s. feed t1 s J = feed t1 s (FILTER (λm. ¬keep m) J)
Proof
  strip_tac >> Induct >> simp[feed_def] >> rw[] >> gvs[feed_def] >>
  Cases_on `feed t1 s (FILTER (λm. ¬keep m) J)` >> simp[]
QED

(* An upgrade sees every kept record of the journal before it as if that
   record had arrived just after the upgrade. *)
Theorem vturn_kept:
  (∀s m. keep m ⇒ t1 s m = (s, [])) ∧
  EVERY (λm. ¬isup m) J1 ∧ isup u ⇒
  feed (vturn t1 t2 mig isup keep) (Old s []) (J1 ++ u :: J2) =
  feed (vturn t1 t2 mig isup keep) (Old s [])
    (FILTER (λm. ¬keep m) J1 ++ u :: (FILTER keep J1 ++ J2))
Proof
  strip_tac >>
  `EVERY (λm. ¬isup m) (FILTER (λm. ¬keep m) J1)`
    by gvs[EVERY_FILTER, EVERY_MEM] >>
  simp[vturn_run] >>
  `FILTER keep (FILTER (λm. ¬keep m) J1) = []`
    by simp[FILTER_EQ_NIL, EVERY_MEM, MEM_FILTER] >>
  `feed t1 s J1 = feed t1 s (FILTER (λm. ¬keep m) J1)`
    by metis_tac[feed_ignored] >>
  pop_assum SUBST1_TAC >> simp[]
QED

(* ---------- when the upgrade's position cannot be seen ---------- *)

(* the new code, through the migration, does what the old code does, at
   every state the old code reaches from s0 on records `ok` *)
Definition simulates_def:
  simulates t1 t2 mig ok s0 ⇔
    ∀J m. EVERY ok J ∧ ok m ⇒
      t2 (mig (FST (feed t1 s0 J))) m =
        (mig (FST (t1 (FST (feed t1 s0 J)) m)),
         SND (t1 (FST (feed t1 s0 J)) m))
End

Theorem simulates_feed:
  simulates t1 t2 mig ok s0 ⇒
  ∀J J0. EVERY ok J0 ∧ EVERY ok J ⇒
    feed t2 (mig (FST (feed t1 s0 J0))) J =
      (mig (FST (feed t1 s0 (J0 ++ J))),
       SND (feed t1 (FST (feed t1 s0 J0)) J))
Proof
  strip_tac >> Induct >> simp[feed_def] >> rpt strip_tac >>
  `t2 (mig (FST (feed t1 s0 J0))) h =
     (mig (FST (t1 (FST (feed t1 s0 J0)) h)), SND (t1 (FST (feed t1 s0 J0)) h))`
    by gvs[simulates_def] >>
  first_x_assum (qspec_then `J0 ++ [h]` mp_tac) >>
  simp[feed_snoc] >> strip_tac >>
  Cases_on `t1 (FST (feed t1 s0 J0)) h` >> gvs[] >>
  Cases_on `feed t1 q J` >> gvs[feed_append, feed_def]
QED

(* The upgrade's position in the journal cannot be observed, in the state
   reached or in any output, exactly when the new code through the
   migration simulates the old code at every state the old code reaches.
   (The first run's upgrade_then_cut assumed the new code replays the old
   logs: this is when that holds.) *)
Theorem position_free_iff:
  isup u ⇒
  ((∀J1 J2. EVERY (λm. ¬isup m ∧ ¬keep m) (J1 ++ J2) ⇒
      feed (vturn t1 t2 mig isup keep) (Old s0 []) (J1 ++ u :: J2) =
      feed (vturn t1 t2 mig isup keep) (Old s0 []) (u :: J1 ++ J2)) ⇔
   simulates t1 t2 mig (λm. ¬isup m ∧ ¬keep m) s0)
Proof
  strip_tac >>
  `∀J1 J2. EVERY (λm. ¬isup m ∧ ¬keep m) J1 ⇒
      feed (vturn t1 t2 mig isup keep) (Old s0 []) (J1 ++ u :: J2) =
      (New (FST (feed t2 (mig (FST (feed t1 s0 J1))) J2)),
       SND (feed t1 s0 J1) ++ SND (feed t2 (mig (FST (feed t1 s0 J1))) J2))`
    by (rpt strip_tac >>
        `EVERY (λm. ¬isup m) J1 ∧ FILTER keep J1 = []`
          by gvs[EVERY_MEM, FILTER_EQ_NIL] >>
        drule_all vturn_run >> simp[]) >>
  `∀J. feed (vturn t1 t2 mig isup keep) (Old s0 []) (u :: J) =
         (New (FST (feed t2 (mig s0) J)), SND (feed t2 (mig s0) J))`
    by (gen_tac >> first_x_assum (qspecl_then [`[]`,`J`] mp_tac) >>
        simp[feed_def]) >>
  simp[] >> eq_tac >> rpt strip_tac
  >- (simp[simulates_def] >> rpt strip_tac >>
      first_assum (qspecl_then [`J`,`[m]`] mp_tac) >>
      first_x_assum (qspecl_then [`J ++ [m]`,`[]`] mp_tac) >>
      Cases_on `t2 (mig (FST (feed t1 s0 J))) m` >>
      simp[feed_def, feed_snoc] >> rpt strip_tac >> gvs[] >>
      metis_tac[APPEND_11])
  >- (drule simulates_feed >> strip_tac >>
      first_assum (qspecl_then [`J2`,`J1`] mp_tac) >>
      first_x_assum (qspecl_then [`J1 ++ J2`,`[]`] mp_tac) >>
      simp[feed_def])
  >- (drule simulates_feed >> strip_tac >>
      first_assum (qspecl_then [`J2`,`J1`] mp_tac) >>
      first_x_assum (qspecl_then [`J1 ++ J2`,`[]`] mp_tac) >>
      simp[feed_def, feed_append])
QED

(* ---------- records and the cut colour ---------- *)

(* A record as a vat reads it (vatSys rec_of): tag, sender, index (two
   bytes), the sender's cut colour, kind, arguments.  A vat emits
   destination, colour, kind, arguments, where the colour is the highest it
   has read (the marker protocol of the living display).  `coloured t` is
   the vat whose turn on the message (sender, kind, arguments) is t. *)
Definition rmsg_def:
  rmsg (r:num list) =
    case r of _::snd::_::_::_::kind::args => (snd, kind, args)
            | _ => (0n, 0n, [])
End

Definition rcol_def:
  rcol (r:num list) = case r of _::_::_::_::col::_ => col | _ => 0n
End

Definition coloured_def:
  coloured t (c:num, s) (r:num list) =
    case r of
      _::snd::_::_::col::kind::args =>
        let c1 = MAX c col in
        let (s1, os) = t s (snd, kind, args) in
          ((c1, s1), MAP (λ(d:num,k:num,a:num list). d :: c1 :: k :: a) os)
    | _ => ((c, s), [])
End

Definition uncolour_def:
  uncolour (m:num list) = case m of d::c::rest => d::rest | _ => m
End

Theorem coloured_feed:
  ∀t J c s. EVERY (λr. 6 ≤ LENGTH r) J ⇒
    FST (feed (coloured t) (c,s) J) =
      (FOLDL MAX c (MAP rcol J), FST (feed t s (MAP rmsg J))) ∧
    MAP uncolour (SND (feed (coloured t) (c,s) J)) =
      MAP (λ(d,k,a). d::k::a) (SND (feed t s (MAP rmsg J)))
Proof
  gen_tac >> Induct >> simp[feed_def] >> rpt gen_tac >> strip_tac >>
  `∃x1 snd x2 x3 col kind args. h = x1::snd::x2::x3::col::kind::args`
    by (Cases_on `h` >> gvs[] >> rename1 `LENGTH t0` >>
        Cases_on `t0` >> gvs[] >> rename1 `LENGTH t0` >>
        Cases_on `t0` >> gvs[] >> rename1 `LENGTH t0` >>
        Cases_on `t0` >> gvs[] >> rename1 `LENGTH t0` >>
        Cases_on `t0` >> gvs[] >> rename1 `LENGTH t0` >>
        Cases_on `t0` >> gvs[]) >>
  gvs[coloured_def, rmsg_def, rcol_def] >>
  Cases_on `t s (snd,kind,args)` >> simp[] >>
  first_x_assum (qspecl_then [`MAX c col`,`q`] mp_tac) >> simp[] >>
  Cases_on `feed (coloured t) (MAX c col,q) J` >>
  Cases_on `feed t q (MAP rmsg J)` >> simp[] >> rpt strip_tac >>
  simp[MAP_MAP_o, combinTheory.o_DEF] >>
  irule MAP_CONG >> simp[pairTheory.FORALL_PROD, uncolour_def]
QED

Theorem FOLDL_MAX:
  ∀l c. FOLDL MAX c l = MAX c (MAX_LIST l)
Proof
  Induct >> simp[MAX_LIST_def, MAX_ASSOC]
QED

Theorem MAX_LIST_FILTER:
  ∀l. MAX (MAX_LIST (FILTER P l)) (MAX_LIST (FILTER (λx. ¬P x) l)) = MAX_LIST l
Proof
  Induct >> simp[MAX_LIST_def] >> rw[MAX_LIST_def] >>
  simp[MAX_DEF] >> rw[] >> gvs[MAX_DEF] >> rw[] >> gvs[]
QED

Theorem position_free:
  isup u ∧ simulates t1 t2 mig (λm. ¬isup m ∧ ¬keep m) s0 ∧
  EVERY (λm. ¬isup m ∧ ¬keep m) (J1 ++ J2) ⇒
  feed (vturn t1 t2 mig isup keep) (Old s0 []) (J1 ++ u :: J2) =
  feed (vturn t1 t2 mig isup keep) (Old s0 []) (u :: J1 ++ J2)
Proof
  metis_tac[position_free_iff]
QED

(* the binary with old and new code, on records the old binary could have
   been given (no upgrade among them), emits exactly what the old one emits
   and is in the corresponding state *)
Theorem coloured_vturn_old:
  ∀J c s pk.
    EVERY (λr. 6 ≤ LENGTH r ∧ ¬isup (rmsg r)) J ⇒
    feed (coloured (vturn t1 t2 mig isup keep)) (c, Old s pk) J =
      ((FST (FST (feed (coloured t1) (c,s) J)),
        Old (SND (FST (feed (coloured t1) (c,s) J)))
            (pk ++ FILTER keep (MAP rmsg J))),
       SND (feed (coloured t1) (c,s) J))
Proof
  Induct >> simp[feed_def] >> rpt gen_tac >> strip_tac >>
  `∃x1 snd x2 x3 col kind args. h = x1::snd::x2::x3::col::kind::args`
    by (Cases_on `h` >> gvs[] >> rename1 `LENGTH t0` >>
        Cases_on `t0` >> gvs[] >> rename1 `LENGTH t0` >>
        Cases_on `t0` >> gvs[] >> rename1 `LENGTH t0` >>
        Cases_on `t0` >> gvs[] >> rename1 `LENGTH t0` >>
        Cases_on `t0` >> gvs[] >> rename1 `LENGTH t0` >>
        Cases_on `t0` >> gvs[]) >>
  gvs[coloured_def, rmsg_def, vturn_def] >>
  Cases_on `t1 s (snd,kind,args)` >> simp[] >>
  first_x_assum (qspecl_then [`MAX c col`,`q`,
     `if keep (snd,kind,args) then pk ++ [(snd,kind,args)] else pk`] mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `feed (coloured t1) (MAX c col,q) J` >> gvs[] >>
  rw[]
QED

(* and across an upgrade record *)
Theorem coloured_vturn_run:
  EVERY (λr. 6 ≤ LENGTH r) (J1 ++ u :: J2) ∧ EVERY (λr. ¬isup (rmsg r)) J1 ∧
  isup (rmsg u) ⇒
  FST (feed (coloured (vturn t1 t2 mig isup keep)) (c, Old s []) (J1 ++ u :: J2)) =
    (FOLDL MAX c (MAP rcol (J1 ++ u :: J2)),
     New (FST (feed t2 (mig (FST (feed t1 s (MAP rmsg J1))))
                (FILTER keep (MAP rmsg J1) ++ MAP rmsg J2))))
Proof
  strip_tac >>
  qspecl_then [`vturn t1 t2 mig isup keep`,`J1 ++ u :: J2`,`c`,`Old s []`]
    mp_tac coloured_feed >>
  impl_tac >- simp[] >> strip_tac >> simp[] >>
  `EVERY (λm. ¬isup m) (MAP rmsg J1)` by gvs[EVERY_MAP] >>
  simp[vturn_run]
QED
