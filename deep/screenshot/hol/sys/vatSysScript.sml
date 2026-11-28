(*
  A live interface as a system of vats: the specification machine.

  A vat is an interaction tree over the vat calls jget / recv / jput / emit
  (vatNode's vtree; for a CakeML program p it is itree_semantics p).  A
  system is a family of vats indexed by a byte, wired by messages:

    out v     the spool of vat v: everything v has emitted, oldest first.
              The message (v,i) is EL i (out v); its first byte is the vat it
              is addressed to.  The spool of `usr` holds what the outside
              world has injected (clicks, publications).
    hist v    the identities (sender, index) of the messages v has consumed,
              oldest first.  A message is pending when it is in a spool and
              in no history.
    pos v     the continuation of v: where it is in its tree.

  Steps: the outside injects a message; a vat performs its next emit; a vat
  that is waiting for input consumes one pending message addressed to it, in
  any order (delivery is reliable, exactly once, and reorders freely).
  There is no journal, no crash and no replay here: this is the machine that
  the cluster of journaling nodes (vatCluster) is proved to refine, and the
  machine in which captures and restores are stated (vatCut).
*)
Theory vatSys
Ancestors
  itree itreeResidual ffi words vatNode
Libs
  preamble

(* ---------- messages ---------- *)

(* the outside world, as a sender *)
Definition usr_def:
  usr = 255w:word8
End

(* the vat a message is addressed to *)
Definition dest_def:
  dest (m:word8 list) = case m of [] => 0w:word8 | d::_ => d
End

(* the 64-byte record a vat reads when it consumes message (u,i) = m:
   tag 1, the sender, the index (two bytes), then 60 bytes of payload *)
Definition rec_of_def:
  rec_of (u:word8) (i:num) (m:word8 list) =
    1w :: u :: n2w i :: n2w (i DIV 256) ::
    TAKE 60 (TL m ++ REPLICATE 60 0w) : word8 list
End

Theorem rec_of_ok:
  rec_ok (rec_of u i m)
Proof
  simp[rec_ok_def, rec_of_def, LENGTH_TAKE_EQ]
QED

Definition recs_def:
  recs (out:word8 -> word8 list list) ids =
    MAP (λ(u,i). rec_of u i (EL i (out u))) ids
End

Theorem recs_ext:
  (∀u i. MEM (u,i) ids ⇒ EL i (o1 u) = EL i (o2 u)) ⇒ recs o1 ids = recs o2 ids
Proof
  rw[recs_def, MAP_EQ_f] >> pairarg_tac >> gvs[]
QED

Theorem recs_snoc:
  recs out (ids ++ [(u,i)]) = recs out ids ++ [rec_of u i (EL i (out u))]
Proof
  simp[recs_def]
QED

Theorem recs_prefix:
  a ≼ b ⇒ recs out a ≼ recs out b
Proof
  rw[recs_def, IS_PREFIX_APPEND] >> simp[]
QED

Theorem recs_length[simp]:
  LENGTH (recs out ids) = LENGTH ids
Proof
  simp[recs_def]
QED

(* ---------- one vat: its run is determined by what it consumed ---------- *)

Theorem mrun_det:
  ∀t J g t1. mrun t J g t1 ⇒ ∀t2. mrun (t:'r vtree) J g t2 ⇒ t1 = t2
Proof
  ho_match_mp_tac mrun_ind >> rw[] >>
  qpat_x_assum `mrun _ _ _ _` mp_tac >>
  simp[Once mrun_cases] >> rw[] >> gvs[]
QED

(* two runs of one tree on comparable inputs are comparable: one is a
   prefix of the other, in records and in outputs together *)
Theorem mrun_cmp:
  ∀t J1 g1 t1. mrun t J1 g1 t1 ⇒
    ∀J2 g2 t2.
      mrun (t:'r vtree) J2 g2 t2 ∧ (J1 ≼ J2 ∨ J2 ≼ J1) ∧ (g1 ≼ g2 ∨ g2 ≼ g1) ⇒
      (J1 ≼ J2 ∧ g1 ≼ g2) ∨ (J2 ≼ J1 ∧ g2 ≼ g1)
Proof
  ho_match_mp_tac mrun_ind >> rw[] >>
  qpat_x_assum `mrun (Vis _ _) _ _ _` mp_tac >>
  simp[Once mrun_cases] >> rw[] >> gvs[] >>
  first_x_assum drule >> simp[]
QED

(* the rest of a run *)
Theorem mrun_rest:
  ∀t J1 g1 t1. mrun t J1 g1 t1 ⇒
    ∀J2 g2 t2. mrun (t:'r vtree) (J1 ++ J2) (g1 ++ g2) t2 ⇒ mrun t1 J2 g2 t2
Proof
  ho_match_mp_tac mrun_ind >> rw[] >>
  qpat_x_assum `mrun (Vis _ _) _ _ _` mp_tac >>
  simp[Once mrun_cases] >> rw[] >> gvs[]
QED

Theorem mrun_trans:
  ∀t J1 g1 t1. mrun t J1 g1 t1 ⇒
    ∀J2 g2 t2. mrun t1 J2 g2 t2 ⇒ mrun (t:'r vtree) (J1 ++ J2) (g1 ++ g2) t2
Proof
  ho_match_mp_tac mrun_ind >> rw[] >>
  simp[Once mrun_cases]
QED

(* ---------- the system ---------- *)

Datatype:
  sys = <| pos  : word8 -> 'r vtree ;
           out  : word8 -> word8 list list ;
           hist : word8 -> (word8 # num) list |>
End

Datatype:
  lab = Inj (word8 list)        (* the outside world injects a message *)
      | Emt word8               (* a vat performs its next emit *)
      | Dlv word8 word8 num     (* vat v consumes message (u,i) *)
End

Definition vat_of_def:
  vat_of (Inj m) = usr ∧
  vat_of (Emt v) = v ∧
  vat_of (Dlv v u i) = v
End

Inductive mstep:
  (∀s m.
     mstep (Inj m) (s:'r sys)
       (s with out := (usr =+ s.out usr ++ [m]) s.out)) ∧
  (∀s v x k.
     v ≠ usr ∧ s.pos v = Vis (ExtCall «emit», x, []) k ⇒
     mstep (Emt v) (s:'r sys)
       (s with <| pos := (v =+ k (INR [])) s.pos;
                  out := (v =+ s.out v ++ [x]) s.out |>)) ∧
  (∀s v u i b k.
     v ≠ usr ∧ s.pos v = Vis (ExtCall «jget», [], b) k ∧
     i < LENGTH (s.out u) ∧ dest (EL i (s.out u)) = v ∧
     (∀w. ¬MEM (u,i) (s.hist w)) ⇒
     mstep (Dlv v u i) (s:'r sys)
       (s with <| pos := (v =+ k (INR (rec_of u i (EL i (s.out u))))) s.pos;
                  hist := (v =+ s.hist v ++ [(u,i)]) s.hist |>))
End

Definition msteps_def:
  msteps = RTC (λa (b:'r sys). ∃l. mstep l a b)
End

Definition minit_def:
  minit (roots:word8 -> 'r vtree) =
    <| pos := roots; out := K []; hist := K [] |>
End

Definition reach_def:
  reach roots (s:'r sys) ⇔ msteps (minit roots) s
End

Theorem mstep_det:
  mstep l s a ∧ mstep l (s:'r sys) b ⇒ a = b
Proof
  rw[mstep_cases] >> gvs[]
QED

(* spools and histories only grow *)
Theorem mstep_mono:
  mstep l s (s2:'r sys) ⇒
  ∀v. s.out v ≼ s2.out v ∧ s.hist v ≼ s2.hist v
Proof
  rw[mstep_cases] >> rw[combinTheory.APPLY_UPDATE_THM]
QED

Theorem msteps_mono:
  ∀s s2. msteps s (s2:'r sys) ⇒
  ∀v. s.out v ≼ s2.out v ∧ s.hist v ≼ s2.hist v
Proof
  simp[msteps_def] >> ho_match_mp_tac RTC_INDUCT >> rw[] >>
  drule mstep_mono >> metis_tac[IS_PREFIX_TRANS]
QED

(* a step of vat v strictly grows v's spool or history *)
Theorem mstep_grows:
  mstep l s (s2:'r sys) ⇒
  LENGTH (s.out (vat_of l)) + LENGTH (s.hist (vat_of l)) <
  LENGTH (s2.out (vat_of l)) + LENGTH (s2.hist (vat_of l))
Proof
  rw[mstep_cases] >> rw[vat_of_def, combinTheory.APPLY_UPDATE_THM]
QED

(* ---------- the invariant: every reachable state is a replay ---------- *)

(* Each vat stands where its tree stands after consuming its history and
   emitting its spool; every consumed message exists and was addressed to its
   consumer; no message is consumed twice. *)
Definition minv_def:
  minv roots (s:'r sys) ⇔
    (∀v. v ≠ usr ⇒
         mrun (roots v) (recs s.out (s.hist v)) (s.out v) (s.pos v)) ∧
    s.pos usr = roots usr ∧ s.hist usr = [] ∧
    (∀v u i. MEM (u,i) (s.hist v) ⇒
             i < LENGTH (s.out u) ∧ dest (EL i (s.out u)) = v) ∧
    (∀v. ALL_DISTINCT (s.hist v))
End

Theorem minv_init:
  minv roots (minit roots)
Proof
  simp[minv_def, minit_def, recs_def] >> simp[Once mrun_cases]
QED

Theorem minv_step:
  minv roots s ∧ mstep l s (s2:'r sys) ⇒ minv roots s2
Proof
  simp[mstep_cases] >> strip_tac >> gvs[]
  >- ( (* Inj *)
    `∀w. recs ((usr =+ s.out usr ++ [m]) s.out) (s.hist w) =
         recs s.out (s.hist w)` by
      (gen_tac >> irule recs_ext >> rw[combinTheory.APPLY_UPDATE_THM] >>
       gvs[minv_def] >> res_tac >> simp[EL_APPEND1]) >>
    gvs[minv_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >>
    res_tac >> gvs[EL_APPEND1])
  >- ( (* Emt *)
    `∀w. recs ((v =+ s.out v ++ [x]) s.out) (s.hist w) =
         recs s.out (s.hist w)` by
      (gen_tac >> irule recs_ext >> rw[combinTheory.APPLY_UPDATE_THM] >>
       gvs[minv_def] >> res_tac >> simp[EL_APPEND1]) >>
    `mrun (roots v) (recs s.out (s.hist v)) (s.out v ++ [x]) (k (INR []))` by
      (irule mrun_emit_snoc >> gvs[minv_def] >> metis_tac[]) >>
    gvs[minv_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >>
    res_tac >> gvs[EL_APPEND1])
  >- ( (* Dlv *)
    `mrun (roots (dest (EL i (s.out u))))
       (recs s.out (s.hist (dest (EL i (s.out u))) ++ [(u,i)])) (s.out (dest (EL i (s.out u))))
       (k (INR (rec_of u i (EL i (s.out u)))))` by
      (simp[recs_snoc] >> irule mrun_jget_snoc >> gvs[minv_def] >> metis_tac[]) >>
    gvs[minv_def, combinTheory.APPLY_UPDATE_THM] >> rw[] >> gvs[] >>
    res_tac >> gvs[ALL_DISTINCT_APPEND])
QED

Theorem minv_steps:
  ∀s s2. msteps s (s2:'r sys) ⇒ minv roots s ⇒ minv roots s2
Proof
  simp[msteps_def] >> ho_match_mp_tac RTC_INDUCT >> rw[] >>
  metis_tac[minv_step]
QED

Theorem reach_minv:
  reach roots (s:'r sys) ⇒ minv roots s
Proof
  rw[reach_def] >> drule minv_steps >> simp[minv_init]
QED

(* ---------- steps of different vats commute ---------- *)

Theorem mstep_comm:
  mstep x a a1 ∧ mstep y (a:'r sys) b ∧ vat_of x ≠ vat_of y ⇒
  ∃b1. mstep y a1 b1 ∧ mstep x b b1
Proof
  rw[mstep_cases] >> gvs[vat_of_def, combinTheory.APPLY_UPDATE_THM] >>
  simp[theorem "sys_component_equality", FUN_EQ_THM,
       combinTheory.APPLY_UPDATE_THM] >>
  rw[] >> gvs[EL_APPEND1] >> metis_tac[]
QED

Theorem slide_first:
  mstep y a (b:'r sys) ∧ (λa b. ∃l. mstep l a b)꙳ b s ∧
  a.hist v = s.hist v ∧ a.out v = s.out v ⇒
  vat_of y ≠ v ∧ b.hist v = s.hist v ∧ b.out v = s.out v
Proof
  strip_tac >>
  `msteps b s` by simp[msteps_def] >>
  drule msteps_mono >> disch_then (qspec_then `v` strip_assume_tac) >>
  drule mstep_mono >> disch_then (qspec_then `v` strip_assume_tac) >>
  `b.hist v = s.hist v ∧ b.out v = s.out v` by metis_tac[IS_PREFIX_ANTISYM] >>
  simp[] >> strip_tac >> drule mstep_grows >> gvs[]
QED

(* A step that vat v can take now, and can still take after a run in which v
   did nothing, slides to the front of that run. *)
Theorem msteps_slide:
  ∀a s. msteps a (s:'r sys) ⇒
    ∀l a1 s2.
      mstep l a a1 ∧ mstep l s s2 ∧
      a.hist (vat_of l) = s.hist (vat_of l) ∧
      a.out (vat_of l) = s.out (vat_of l) ⇒
      msteps a1 s2
Proof
  simp[msteps_def] >> ho_match_mp_tac RTC_STRONG_INDUCT >> conj_tac
  >- (rw[] >> `a1 = s2` by metis_tac[mstep_det] >> simp[]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `vat_of l ≠ vat_of l' ∧ a'.hist (vat_of l') = s.hist (vat_of l') ∧
   a'.out (vat_of l') = s.out (vat_of l')` by metis_tac[slide_first] >>
  `∃b1. mstep l a1 b1 ∧ mstep l' a' b1` by metis_tac[mstep_comm] >>
  first_x_assum (qspecl_then [`l'`,`b1`,`s2`] mp_tac) >> simp[] >> strip_tac >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac `b1` >> simp[] >>
  metis_tac[]
QED
