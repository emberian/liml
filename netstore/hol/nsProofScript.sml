(*
  netstore: what is claimed, as statements over the definitions that run
  (nsLog, nsSync, nsGate) and over the vat base (vatSys, vatCut, vatCluster).
  Specification only: this file is not rendered by res/derive.

  UNBUILT.  One attempt on hbox (2026-12-01) stopped at the first proof
  (chain_append: tactic failure, not looked into), so NO statement or proof
  below has been checked by HOL, and the proof scripts are first drafts.
  Proof scripts are written for: chain_append, chain_snoc, cstep_spool_grows,
  prefix_next, replicated_refines, replicated_vatSys, copies_at_rest,
  snapshot_replay, snapshot_then_tail, gate_delivers_granted.  `cheat` with
  a plan: chain_inj, cut_ok_consistent, appends_next_to_replica,
  gate_grants_by_gift, send_grants_what_was_sent.
  design/NETSTORE.md section 9 says which are known results.
*)
Theory nsProof
Ancestors
  itree itreeResidual ffi words vatNode vatSys vatCut vatCluster
  mlstring resBase nsHash nsLog nsSync nsGate
Libs
  preamble

(* ---------- 1. the chain ---------- *)

Theorem chain_append:
  ∀a h b. chain h (a ++ b) = chain (chain h a) b
Proof
  Induct >> simp[chain_def]
QED

Theorem chain_snoc:
  chain h (a ++ [e]) = link (chain h a) e
Proof
  simp[chain_append, chain_def]
QED

(* no two inputs that occur hash alike *)
Definition no_collision_def:
  no_collision (s:char list set) ⇔ ∀x y. x ∈ s ∧ y ∈ s ∧ sha256 x = sha256 y ⇒ x = y
End

(* the inputs hashed on the way from head h over the records es *)
Definition chain_inputs_def:
  (chain_inputs h [] = {}) ∧
  (chain_inputs h (e::es) =
     {CHR 0 :: e; CHR 1 :: (h ++ leaf e)} ∪ chain_inputs (link h e) es)
End

(* KNOWN (hash chains; RFC 6962 section 2.1 for trees): a head names its
   records.  Plan: SNOC induction on a and b; equal links give equal
   link inputs by no_collision; LENGTH (sha256 x) = 32 splits h ++ leaf e. *)
Theorem chain_inj:
  ∀a b h.
    LENGTH a = LENGTH b ∧ no_collision (chain_inputs h a ∪ chain_inputs h b) ∧
    chain h a = chain h b ⇒ a = b
Proof
  cheat
QED

(* ---------- 2. replicated spools refine the cluster ---------- *)

(* Several machines.  place v is the machine that runs vat v and writes its
   journal and spool: r.base is the cluster of vatCluster, each log where
   its writer is.  copy m u is machine m's replica of the spool of a vat u
   that runs elsewhere. *)
Datatype:
  rclu = <| base : 'r clu ; copy : num -> word8 -> word8 list list |>
End

(* the spool of u as a vat on machine m can read it *)
Definition sees_def:
  sees (place:word8 -> num) (r:'r rclu) m u =
    if place u = m then r.base.spool u else r.copy m u
End

Inductive rstep:
  (* a replica takes the next record of the original: what ns_step and the
     log device do between them (appends_next_to_replica, logdev R1) *)
  (∀roots place r m u.
     place u ≠ m ∧ LENGTH (r.copy m u) < LENGTH (r.base.spool u) ⇒
     rstep roots place (r:'r rclu)
       (r with copy :=
          (m =+ (u =+ r.copy m u ++ [EL (LENGTH (r.copy m u)) (r.base.spool u)])
                  (r.copy m)) r.copy)) ∧
  (* a step of the cluster; a vat receives only a message its own machine holds *)
  (∀roots place r b.
     cstep roots r.base b ∧
     (∀v u i. (b.node v).cur = SOME (u,i) ∧ (r.base.node v).cur ≠ SOME (u,i) ⇒
              i < LENGTH (sees place r (place v) u)) ⇒
     rstep roots place (r:'r rclu) (r with base := b))
End

Definition rinit_def:
  rinit (roots:word8 -> 'r vtree) = <| base := cinit roots; copy := K (K []) |>
End

Theorem cstep_spool_grows:
  cstep roots (c:'r clu) c2 ⇒ ∀u. c.spool u ≼ c2.spool u
Proof
  rw[Once cstep_cases] >> rw[combinTheory.APPLY_UPDATE_THM] >> rw[]
QED

Theorem prefix_next:
  ∀l s. l ≼ s ∧ LENGTH l < LENGTH s ⇒ l ++ [EL (LENGTH l) s] ≼ s
Proof
  rw[IS_PREFIX_APPEND] >> Cases_on `l'` >> gvs[] >>
  simp[EL_APPEND2] >> metis_tac[APPEND, APPEND_ASSOC]
QED

(* Every run of the machines is a run of the cluster, and every replica is
   at every moment a prefix of its original.  (With the names removed: log
   shipping from a single writer.  It is a restriction of cstep, so the
   refinement is immediate; the content is the invariant, which is what the
   replicator and the device must keep, and replicated_vatSys below.) *)
Theorem replicated_refines:
  ∀r. RTC (rstep roots place) (rinit roots) (r:'r rclu) ⇒
      RTC (cstep roots) (cinit roots) r.base ∧
      ∀m u. r.copy m u ≼ r.base.spool u
Proof
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >> conj_tac
  >- simp[rinit_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `rstep _ _ _ _` (strip_assume_tac o SIMP_RULE (srw_ss()) [Once rstep_cases]) >>
  gvs[]
  >- (rw[combinTheory.APPLY_UPDATE_THM] >> rw[] >> metis_tac[prefix_next])
  >- (conj_tac
      >- (irule (CONJUNCT2 (SPEC_ALL RTC_CASES2)) >> metis_tac[])
      >- metis_tac[cstep_spool_grows, IS_PREFIX_TRANS])
QED

(* so several machines of journalling, crashing nodes with replicated
   spools have only runs of the specification machine *)
Theorem replicated_vatSys:
  (∀v. vat_tree (roots v)) ∧ RTC (rstep roots place) (rinit roots) (r:'r rclu) ⇒
  ∃m. reach roots m ∧ m.out = r.base.spool ∧
      ∀v. m.hist v = MAP FST (r.base.node v).journal
Proof
  metis_tac[replicated_refines, cluster_refines]
QED

(* KNOWN (anti-entropy over a prefix order with one writer): when no
   replica can take a record, every replica is its original. *)
Theorem copies_at_rest:
  (∀m u. r.copy m u ≼ r.base.spool u) ∧
  (∀m u. place u ≠ m ⇒ ¬(LENGTH (r.copy m u) < LENGTH ((r:'r rclu).base.spool u))) ⇒
  ∀m u. place u ≠ m ⇒ r.copy m u = r.base.spool u
Proof
  rw[] >> first_x_assum (qspecl_then [`m`,`u`] assume_tac) >>
  first_x_assum (qspecl_then [`m`,`u`] assume_tac) >> gvs[] >>
  gvs[IS_PREFIX_APPEND] >> Cases_on `l` >> gvs[]
QED

(* The replicator hands the device, for a replica, only the record it
   holds every record before.  Plan: unfold ns_step to on_data, the one
   place cmd_append is built; the other commands begin with other bytes. *)
Theorem appends_next_to_replica:
  ns_step s ev = (s2, cmds) ∧ MEM (cmd_append q l i b) cmds ⇒
  ∃x. find_log l s.nlogs = SOME x ∧ ¬x.lloc ∧ x.lst = 1 ∧ i = x.lnext
Proof
  cheat
QED

(* ---------- 3. a cut that passes the check is consistent ---------- *)

(* vatCut.consistent at the widened base, with the bytes: every message a
   journal of the cut consumed from a vat is in that vat's spool prefix, is
   the frame consumed, and was addressed to the consumer.  Plan: induction
   over jrn_faults; each fault constructor is one failed conjunct. *)
Theorem cut_ok_consistent:
  cut_ok cut ∧ MEM c cut ∧ MEM r c.cjrn ∧ dec_delivery r = SOME (u, i, frame) ∧ u ≠ [] ⇒
  ∃d. find_cutv u cut = SOME d ∧ nth i d.cout = SOME frame ∧ frame_to frame = c.cvat
Proof
  cheat
QED

(* ---------- 4. truncation keeps replay ---------- *)

(* PROVED BEFORE (vatSys.mrun_rest, mrun_trans): a vat that stands at t1
   after the records J1 is a snapshot of them; replaying the rest from the
   snapshot is replaying everything from the start. *)
Theorem snapshot_replay:
  mrun t J1 g1 t1 ∧ mrun (t:'r vtree) (J1 ++ J2) (g1 ++ g2) t2 ⇒ mrun t1 J2 g2 t2
Proof
  metis_tac[mrun_rest]
QED

Theorem snapshot_then_tail:
  mrun t J1 g1 t1 ∧ mrun t1 J2 g2 t2 ⇒ mrun (t:'r vtree) (J1 ++ J2) (g1 ++ g2) t2
Proof
  metis_tac[mrun_trans]
QED

(* ---------- 5. a gate gives a peer nothing it was not granted ---------- *)

Definition granted_def:
  granted gs p r ⇔
    (∃i k. ALOOKUP (gate_of gs p).xexp i = SOME (r, k)) ∨
    (∃gf n. ALOOKUP (gate_of gs p).xgift (gf, n) = SOME r)
End

(* whatever a peer sends, what is delivered is addressed to something in
   that peer's table, and the tables do not change *)
Theorem gate_delivers_granted:
  gate_in gs p e = (gs2, Deliver t rs body) ⇒ granted gs p t ∧ gs2 = gs
Proof
  simp[gate_in_def, granted_def, target_of_def] >>
  rpt (BasicProvers.TOP_CASE_TAC >> gvs[]) >> rw[] >> gvs[] >> metis_tac[]
QED

(* an entry from peer p adds to a table only a gift of something p itself
   was granted.  Plan: unfold gate_in; ALOOKUP over aupd and adel. *)
Theorem gate_grants_by_gift:
  gate_in gs p e = (gs2, res) ∧ granted gs2 q r ⇒
  granted gs q r ∨ (granted gs p r ∧ ∃n i. e = GProvide q n i)
Proof
  cheat
QED

(* a reference sent by a resident to peer p adds to p's table that
   reference and nothing else, and to no other table anything *)
Theorem send_grants_what_was_sent:
  send_ref gs p r = SOME (gs2, d, others) ∧ granted gs2 q x ⇒
  granted gs q x ∨ (q = p ∧ x = r)
Proof
  cheat
QED
