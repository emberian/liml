(*
  A cluster of journalling nodes refines the system of vats (vatSys).

  Each vat runs on a node as in vatNode: a durable journal read back through
  a cursor, live inputs when the journal is exhausted, and a crash at any
  step that restarts the tree from its root with only the journal kept.  The
  nodes are wired by a transport with three properties, each of which is a
  rule below and an assumption about the trusted C side:

    spool      a message, once released, stays available until consumed;
               the k-th emit of a node since its (re)start is released only
               if the sender's spool holds fewer than k+1 messages
               (deduplication by sender and index: a replaying node repeats
               its emits and they are dropped);
    recv       hands the node any released message addressed to it whose
               identity is in no journal (any order: delivery reorders);
    jput       appends the record together with the identity of the message
               it came from; that journal entry is the acknowledgement.
               A message received but not journalled when the node dies is
               handed out again.

  cluster_refines: whatever the cluster does, crashes included, there is a
  run of the specification machine with the same spools and the same
  consumed messages.  The simulation is stated for any pair of related
  states, so it also covers a cluster started from a restored capture
  (restored_related).
*)
Theory vatCluster
Ancestors
  itree itreeResidual ffi words vatNode vatSys vatCut
Libs
  preamble

Datatype:
  cnode = <| cpos    : 'r vtree ;
             journal : ((word8 # num) # word8 list) list ;
             cursor  : num ;
             sent    : num ;
             cur     : (word8 # num) option |>
End

Datatype:
  clu = <| node : word8 -> 'r cnode ; spool : word8 -> word8 list list |>
End

Inductive cstep:
  (* the outside injects a message *)
  (∀roots c m.
     cstep roots (c:'r clu)
       (c with spool := (usr =+ c.spool usr ++ [m]) c.spool)) ∧
  (* jget: the next journal record *)
  (∀roots c v n cf b k.
     v ≠ usr ∧ n = c.node v ∧
     n.cpos = Vis (ExtCall «jget», cf, b) k ∧ n.cursor < LENGTH n.journal ⇒
     cstep roots (c:'r clu)
       (c with node := (v =+ n with <| cpos := k (INR (SND (EL n.cursor n.journal)));
                                       cursor := n.cursor + 1 |>) c.node)) ∧
  (* jget: journal exhausted, any reply without the record tag *)
  (∀roots c v n cf b k r0.
     v ≠ usr ∧ n = c.node v ∧
     n.cpos = Vis (ExtCall «jget», cf, b) k ∧ ¬(n.cursor < LENGTH n.journal) ∧
     LENGTH r0 = LENGTH b ∧ HD r0 ≠ 1w ⇒
     cstep roots (c:'r clu)
       (c with node := (v =+ n with cpos := k (INR r0)) c.node)) ∧
  (* recv: any released message addressed to v that is in no journal *)
  (∀roots c v n cf b k u i x.
     v ≠ usr ∧ n = c.node v ∧
     n.cpos = Vis (ExtCall «recv», cf, b) k ∧ LENGTH b = 64 ∧
     i < LENGTH (c.spool u) ∧ dest (EL i (c.spool u)) = v ∧
     (∀w. ¬MEM (u,i) (MAP FST (c.node w).journal)) ⇒
     cstep roots (c:'r clu)
       (c with node :=
          (v =+ n with <| cpos := k (INR (x :: TL (rec_of u i (EL i (c.spool u)))));
                          cur := SOME (u,i) |>) c.node)) ∧
  (* jput: journal the record with the identity of the message in hand *)
  (∀roots c v n rcd k id.
     v ≠ usr ∧ n = c.node v ∧
     n.cpos = Vis (ExtCall «jput», rcd, []) k ∧ n.cur = SOME id ⇒
     cstep roots (c:'r clu)
       (c with node :=
          (v =+ n with <| cpos := k (INR []); journal := n.journal ++ [(id,rcd)];
                          cursor := LENGTH n.journal + 1; cur := NONE |>) c.node)) ∧
  (* emit: released only if it is new *)
  (∀roots c v n x k.
     v ≠ usr ∧ n = c.node v ∧
     n.cpos = Vis (ExtCall «emit», x, []) k ⇒
     cstep roots (c:'r clu)
       (c with <| node := (v =+ n with <| cpos := k (INR []); sent := n.sent + 1 |>) c.node;
                  spool := if n.sent < LENGTH (c.spool v) then c.spool
                           else (v =+ c.spool v ++ [x]) c.spool |>)) ∧
  (* crash: everything but the journal and the spools is lost *)
  (∀roots c v n.
     v ≠ usr ∧ n = c.node v ⇒
     cstep roots (c:'r clu)
       (c with node :=
          (v =+ n with <| cpos := roots v; cursor := 0; sent := 0; cur := NONE |>)
          c.node))
End

Definition cinit_def:
  cinit (roots:word8 -> 'r vtree) =
    <| node := (λv. <| cpos := roots v; journal := []; cursor := 0; sent := 0;
                       cur := NONE |>);
       spool := K [] |>
End

(* ---------- the relation between a cluster and the machine ---------- *)

Definition ninv_def:
  ninv (roots:word8 -> 'r vtree) (c:'r clu) (m:'r sys) v ⇔
    (c.node v).sent ≤ LENGTH (c.spool v) ∧
    (((c.node v).cursor ≤ LENGTH (c.node v).journal ∧ (c.node v).cur = NONE ∧
      vat_tree (c.node v).cpos ∧
      mrun (roots v) (TAKE (c.node v).cursor (MAP SND (c.node v).journal))
        (TAKE (c.node v).sent (c.spool v)) (c.node v).cpos) ∨
     (∃b k r0.
        (c.node v).cursor = LENGTH (c.node v).journal ∧
        (c.node v).sent = LENGTH (c.spool v) ∧
        m.pos v = Vis (ExtCall «jget», [], b) k ∧ vat_tree (m.pos v) ∧
        LENGTH r0 = 64 ∧ HD r0 ≠ 1w ∧
        (((c.node v).cpos = k (INR r0) ∧ (c.node v).cur = NONE) ∨
         ∃k2 x u i.
           k (INR r0) = Vis (ExtCall «recv», [], r0) k2 ∧
           (c.node v).cpos = k2 (INR (x :: TL (rec_of u i (EL i (c.spool u))))) ∧
           (c.node v).cur = SOME (u,i) ∧ i < LENGTH (c.spool u) ∧
           dest (EL i (c.spool u)) = v ∧ (∀w. ¬MEM (u,i) (m.hist w)))))
End

Definition related_def:
  related roots (c:'r clu) (m:'r sys) ⇔
    m.out = c.spool ∧
    (∀v. m.hist v = MAP FST (c.node v).journal) ∧
    (∀v. MAP SND (c.node v).journal = recs c.spool (m.hist v)) ∧
    minv roots m ∧
    ∀v. v ≠ usr ⇒ ninv roots c m v
End

Theorem related_init:
  (∀v. vat_tree (roots v)) ⇒ related roots (cinit roots) (minit roots)
Proof
  rw[related_def, cinit_def, ninv_def, recs_def, minv_init] >>
  simp[minit_def] >> simp[Once mrun_cases]
QED

val upd = combinTheory.APPLY_UPDATE_THM;

(* ---------- shapes of a vat tree ---------- *)

Theorem vt_emit:
  vat_tree (Vis (ExtCall «emit», x, []) k : 'r vtree) ⇒ vat_tree (k (INR []))
Proof
  simp[Once vat_tree_cases]
QED

Theorem vt_jget:
  vat_tree (Vis (ExtCall «jget», cf, b) k : 'r vtree) ⇒
  cf = [] ∧ LENGTH b = 64 ∧ ∀q. LENGTH q = 63 ⇒ vat_tree (k (INR (1w::q)))
Proof
  simp[Once vat_tree_cases] >> rw[]
QED

Theorem vt_not_recv:
  ¬vat_tree (Vis (ExtCall «recv», cf, b) k : 'r vtree)
Proof
  simp[Once vat_tree_cases]
QED

Theorem vt_not_jput:
  ¬vat_tree (Vis (ExtCall «jput», cf, b) k : 'r vtree)
Proof
  simp[Once vat_tree_cases]
QED

Theorem rec_of_cons:
  rec_of u i m = 1w :: TL (rec_of u i m) ∧ LENGTH (TL (rec_of u i m)) = 63
Proof
  simp[rec_of_def, LENGTH_TAKE_EQ]
QED

Theorem prefix_el[local]:
  l1 ≼ l2 ∧ n < LENGTH l1 ⇒ EL n l1 = EL n l2
Proof
  rw[IS_PREFIX_APPEND] >> simp[EL_APPEND1]
QED

(* what is left of a run after a replaying node's part of it *)
Theorem mrun_left:
  mrun t (TAKE cu J) (TAKE se g) p ∧ mrun (t:'r vtree) J g q ⇒
  mrun p (DROP cu J) (DROP se g) q
Proof
  strip_tac >> irule mrun_rest >>
  qexistsl_tac [`TAKE cu J`,`TAKE se g`,`t`] >> simp[]
QED

(* a node that no step touched keeps its invariant *)
Theorem ninv_frame:
  ninv roots c m w ∧ c2.node w = c.node w ∧ c2.spool w = c.spool w ∧
  (∀u. c.spool u ≼ c2.spool u) ∧ m2.pos w = m.pos w ∧
  (∀u i. dest (EL i (c.spool u)) = w ∧ (∀x. ¬MEM (u,i) (m.hist x)) ⇒
         ∀x. ¬MEM (u,i) (m2.hist x)) ⇒
  ninv roots (c2:'r clu) (m2:'r sys) w
Proof
  simp[ninv_def] >> strip_tac >> gvs[] >>
  TRY (
    `i < LENGTH (c2.spool u) ∧ EL i (c2.spool u) = EL i (c.spool u)` by
      (`c.spool u ≼ c2.spool u` by simp[] >>
       imp_res_tac IS_PREFIX_LENGTH >> simp[] >>
       irule EQ_SYM >> irule prefix_el >> simp[])) >>
  simp[] >> metis_tac[]
QED

(* ---------- the simulation, one kind of step at a time ---------- *)

(* facts about the spools of related states that every case uses *)
Theorem related_valid:
  related roots (c:'r clu) (m:'r sys) ⇒
  ∀v u i. MEM (u,i) (m.hist v) ⇒ i < LENGTH (c.spool u)
Proof
  rw[related_def, minv_def] >> metis_tac[]
QED

Theorem recs_grow:
  (∀u. sp u ≼ sp2 u) ∧ (∀u i. MEM (u,i) ids ⇒ i < LENGTH (sp u)) ⇒
  recs sp2 ids = recs sp ids
Proof
  rw[] >> irule recs_ext >> rw[] >> irule EQ_SYM >> irule prefix_el >>
  simp[] >> res_tac
QED

Theorem recs_el:
  n < LENGTH ids ⇒ ∃q. EL n (recs sp ids) = 1w::q ∧ LENGTH q = 63
Proof
  rw[recs_def, EL_MAP] >> Cases_on `EL n ids` >> simp[] >>
  metis_tac[rec_of_cons]
QED

Theorem journal_el[local]:
  MAP SND (j:((word8 # num) # word8 list) list) = recs sp ids ∧ n < LENGTH j ⇒
  ∃q. SND (EL n j) = 1w::q ∧ LENGTH q = 63
Proof
  strip_tac >>
  `n < LENGTH ids` by metis_tac[LENGTH_MAP, recs_length] >>
  `EL n (MAP SND j) = SND (EL n j)` by (irule EL_MAP >> simp[]) >>
  metis_tac[recs_el]
QED

Theorem drop_cons[local]:
  DROP n l = h::t ⇒ n < LENGTH l ∧ EL n l = h ∧ DROP (n + 1) l = t
Proof
  Cases_on `n < LENGTH l`
  >- (`EL n l = HD (DROP n l) ∧ DROP (n + 1) l = DROP 1 (DROP n l)` by
        simp[HD_DROP, DROP_DROP_T] >>
      strip_tac >> gvs[]) >>
  simp[DROP_LENGTH_TOO_LONG]
QED

val rec_tl = GSYM (CONJUNCT1 rec_of_cons);
val rec_len = CONJUNCT2 rec_of_cons;

(* what `related` says about one node *)
Theorem related_node:
  related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ⇒
  ninv roots c m v ∧ m.out = c.spool ∧ minv roots m ∧
  (∀w. m.hist w = MAP FST (c.node w).journal) ∧
  recs c.spool (MAP FST (c.node v).journal) = MAP SND (c.node v).journal ∧
  mrun (roots v) (MAP SND (c.node v).journal) (c.spool v) (m.pos v) ∧
  ∀n. n < LENGTH (c.node v).journal ⇒
      ∃q. SND (EL n (c.node v).journal) = 1w::q ∧ LENGTH q = 63
Proof
  strip_tac >>
  `minv roots m` by fs[related_def] >>
  `mrun (roots v) (recs m.out (m.hist v)) (m.out v) (m.pos v)` by fs[minv_def] >>
  `m.out = c.spool ∧ ninv roots c m v ∧
   MAP SND (c.node v).journal = recs c.spool (m.hist v)` by fs[related_def] >>
  `∀n. n < LENGTH (c.node v).journal ⇒
       ∃q. SND (EL n (c.node v).journal) = 1w::q ∧ LENGTH q = 63` by
    metis_tac[journal_el] >>
  `∀w. m.hist w = MAP FST (c.node w).journal` by fs[related_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac[]
QED

(* the three shapes of a node, with the tree positions spelled out *)
Theorem ninv_shape:
  ninv roots (c:'r clu) (m:'r sys) v ⇒
  (c.node v).sent ≤ LENGTH (c.spool v) ∧
  (((c.node v).cursor ≤ LENGTH (c.node v).journal ∧ (c.node v).cur = NONE ∧
    vat_tree (c.node v).cpos ∧
    mrun (roots v) (TAKE (c.node v).cursor (MAP SND (c.node v).journal))
      (TAKE (c.node v).sent (c.spool v)) (c.node v).cpos) ∨
   (∃b k r0 k2.
      (c.node v).cursor = LENGTH (c.node v).journal ∧
      (c.node v).sent = LENGTH (c.spool v) ∧
      m.pos v = Vis (ExtCall «jget», [], b) k ∧ vat_tree (m.pos v) ∧
      LENGTH r0 = 64 ∧ HD r0 ≠ 1w ∧
      k (INR r0) = Vis (ExtCall «recv», [], r0) k2 ∧
      (c.node v).cpos = Vis (ExtCall «recv», [], r0) k2 ∧
      (c.node v).cur = NONE) ∨
   (∃b k r0 k2 k3 u i.
      (c.node v).cursor = LENGTH (c.node v).journal ∧
      (c.node v).sent = LENGTH (c.spool v) ∧
      m.pos v = Vis (ExtCall «jget», [], b) k ∧ vat_tree (m.pos v) ∧
      LENGTH r0 = 64 ∧ HD r0 ≠ 1w ∧
      k (INR r0) = Vis (ExtCall «recv», [], r0) k2 ∧
      (c.node v).cpos =
        Vis (ExtCall «jput», rec_of u i (EL i (c.spool u)), []) k3 ∧
      k3 (INR []) = k (INR (rec_of u i (EL i (c.spool u)))) ∧
      vat_tree (k (INR (rec_of u i (EL i (c.spool u))))) ∧
      (c.node v).cur = SOME (u,i) ∧ i < LENGTH (c.spool u) ∧
      dest (EL i (c.spool u)) = v ∧ (∀w. ¬MEM (u,i) (m.hist w))))
Proof
  simp[ninv_def] >> strip_tac
  >- simp[]
  >- (`vat_tree (Vis (ExtCall «jget»,[],b) k : 'r vtree)` by metis_tac[] >>
      drule_all vat_jget_live >> strip_tac >>
      disj2_tac >> disj1_tac >> qexistsl_tac [`b`,`k`,`r0`,`k2`] >> gvs[])
  >- (`vat_tree (Vis (ExtCall «jget»,[],b) k : 'r vtree)` by metis_tac[] >>
      drule_all vat_jget_live >> strip_tac >>
      first_x_assum (qspecl_then [`x`,`TL (rec_of u i (EL i (c.spool u)))`]
                       (strip_assume_tac o SRULE [rec_len, rec_tl])) >>
      disj2_tac >> disj2_tac >>
      qexistsl_tac [`b`,`k`,`r0`,`k2`,`k3`,`u`,`i`] >> gvs[])
QED

Theorem ninv_jget:
  ninv roots (c:'r clu) (m:'r sys) v ∧
  (c.node v).cpos = Vis (ExtCall «jget», cf, b) k ⇒
  cf = [] ∧ LENGTH b = 64 ∧ (∀q. LENGTH q = 63 ⇒ vat_tree (k (INR (1w::q)))) ∧
  (c.node v).cur = NONE ∧ (c.node v).cursor ≤ LENGTH (c.node v).journal ∧
  (c.node v).sent ≤ LENGTH (c.spool v) ∧
  mrun (roots v) (TAKE (c.node v).cursor (MAP SND (c.node v).journal))
    (TAKE (c.node v).sent (c.spool v)) (c.node v).cpos ∧
  vat_tree (c.node v).cpos
Proof
  strip_tac >> drule ninv_shape >> strip_tac >> gvs[] >>
  drule vt_jget >> simp[]
QED

Theorem ninv_emit:
  ninv roots (c:'r clu) (m:'r sys) v ∧
  (c.node v).cpos = Vis (ExtCall «emit», x, []) k ⇒
  vat_tree (k (INR [])) ∧
  (c.node v).cur = NONE ∧ (c.node v).cursor ≤ LENGTH (c.node v).journal ∧
  (c.node v).sent ≤ LENGTH (c.spool v) ∧
  mrun (roots v) (TAKE (c.node v).cursor (MAP SND (c.node v).journal))
    (TAKE (c.node v).sent (c.spool v)) (c.node v).cpos
Proof
  strip_tac >> drule ninv_shape >> strip_tac >> gvs[] >>
  drule vt_emit >> simp[]
QED

Theorem ninv_recv:
  ninv roots (c:'r clu) (m:'r sys) v ∧
  (c.node v).cpos = Vis (ExtCall «recv», cf, rb) rk ⇒
  ∃b k. cf = [] ∧ (c.node v).cursor = LENGTH (c.node v).journal ∧
        (c.node v).sent = LENGTH (c.spool v) ∧ (c.node v).cur = NONE ∧
        m.pos v = Vis (ExtCall «jget», [], b) k ∧ vat_tree (m.pos v) ∧
        LENGTH rb = 64 ∧ HD rb ≠ 1w ∧
        k (INR rb) = Vis (ExtCall «recv», [], rb) rk
Proof
  strip_tac >> drule ninv_shape >> strip_tac >> gvs[vt_not_recv] >> metis_tac[]
QED

Theorem ninv_jput:
  ninv roots (c:'r clu) (m:'r sys) v ∧
  (c.node v).cpos = Vis (ExtCall «jput», rcd, []) jk ∧
  (c.node v).cur = SOME (u,i) ⇒
  ∃b k. (c.node v).cursor = LENGTH (c.node v).journal ∧
        (c.node v).sent = LENGTH (c.spool v) ∧
        m.pos v = Vis (ExtCall «jget», [], b) k ∧
        rcd = rec_of u i (EL i (c.spool u)) ∧
        jk (INR []) = k (INR rcd) ∧ vat_tree (k (INR rcd)) ∧
        i < LENGTH (c.spool u) ∧ dest (EL i (c.spool u)) = v ∧
        (∀w. ¬MEM (u,i) (m.hist w))
Proof
  strip_tac >> drule ninv_shape >> strip_tac >> gvs[vt_not_jput] >> metis_tac[]
QED

(* a step of node v that the machine does not see *)
Theorem sim_silent:
  ∀v roots c m c2.
  related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ∧ c2.spool = c.spool ∧
  (∀w. w ≠ v ⇒ c2.node w = c.node w) ∧
  (c2.node v).journal = (c.node v).journal ∧ ninv roots c2 m v ⇒
  related roots (c2:'r clu) m
Proof
  rpt gen_tac >> strip_tac >>
  `∀w. (c2.node w).journal = (c.node w).journal` by
    (gen_tac >> Cases_on `w = v` >> simp[]) >>
  `∀w. w ≠ usr ⇒ ninv roots c2 m w` by
    (rpt strip_tac >> Cases_on `w = v` >- simp[] >>
     `ninv roots c m w` by fs[related_def] >>
     drule_then irule ninv_frame >> simp[]) >>
  fs[related_def]
QED

(* a step of node v that the machine takes too *)
Theorem related_intro:
  ∀v roots c m c2 m2.
  related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ∧
  m2.out = c2.spool ∧ minv roots m2 ∧ (∀u. c.spool u ≼ c2.spool u) ∧
  (∀w. w ≠ v ⇒ c2.node w = c.node w ∧ c2.spool w = c.spool w ∧
               m2.pos w = m.pos w ∧ m2.hist w = m.hist w) ∧
  m2.hist v = MAP FST (c2.node v).journal ∧
  MAP SND (c2.node v).journal = recs c2.spool (m2.hist v) ∧
  (∀u i. dest (EL i (c.spool u)) ≠ v ∧ (∀x. ¬MEM (u,i) (m.hist x)) ⇒
         ¬MEM (u,i) (m2.hist v)) ∧
  ninv roots c2 m2 v ⇒
  related roots (c2:'r clu) (m2:'r sys)
Proof
  rpt gen_tac >> strip_tac >>
  `∀w. m2.hist w = MAP FST (c2.node w).journal` by
    (gen_tac >> Cases_on `w = v` >- simp[] >>
     `c2.node w = c.node w ∧ m2.hist w = m.hist w` by metis_tac[] >>
     fs[related_def]) >>
  `∀w. MAP SND (c2.node w).journal = recs c2.spool (m2.hist w)` by
    (gen_tac >> Cases_on `w = v` >- metis_tac[] >>
     `c2.node w = c.node w ∧ m2.hist w = m.hist w` by metis_tac[] >>
     `recs c2.spool (m.hist w) = recs c.spool (m.hist w)` by
       (irule recs_grow >> simp[] >> drule related_valid >> metis_tac[]) >>
     `MAP SND (c.node w).journal = recs c.spool (m.hist w)` by fs[related_def] >>
     metis_tac[]) >>
  `∀w. w ≠ usr ⇒ ninv roots c2 m2 w` by
    (rpt strip_tac >> Cases_on `w = v` >- metis_tac[] >>
     `ninv roots c m w` by fs[related_def] >>
     drule_then irule ninv_frame >> rpt conj_tac >> TRY (metis_tac[]) >>
     rpt strip_tac >> Cases_on `x = v` >> metis_tac[]) >>
  simp[related_def]
QED

Theorem sim_inject:
  related roots (c:'r clu) (m:'r sys) ⇒
  ∃m2. mstep (Inj x) m m2 ∧
       related roots (c with spool := (usr =+ c.spool usr ++ [x]) c.spool) m2
Proof
  strip_tac >>
  qabbrev_tac `m2 = m with out := (usr =+ m.out usr ++ [x]) m.out` >>
  `mstep (Inj x) m m2` by simp[mstep_cases, Abbr `m2`] >>
  `minv roots m` by fs[related_def] >>
  `minv roots m2` by (irule minv_step >> metis_tac[]) >>
  qexists_tac `m2` >> simp[] >>
  qabbrev_tac `c2 = c with spool := (usr =+ c.spool usr ++ [x]) c.spool` >>
  `m.out = c.spool` by fs[related_def] >>
  `∀u. c.spool u ≼ c2.spool u` by rw[Abbr `c2`, upd] >>
  `∀w. recs c2.spool (m.hist w) = recs c.spool (m.hist w)` by
    (gen_tac >> irule recs_grow >> simp[] >> drule related_valid >> metis_tac[]) >>
  `m2.out = c2.spool ∧ m2.hist = m.hist ∧ m2.pos = m.pos ∧ c2.node = c.node ∧
   ∀w. w ≠ usr ⇒ c2.spool w = c.spool w` by simp[Abbr `m2`, Abbr `c2`, upd] >>
  `∀w. w ≠ usr ⇒ ninv roots c2 m2 w` by
    (rpt strip_tac >> `ninv roots c m w` by fs[related_def] >>
     drule_then irule ninv_frame >> simp[]) >>
  simp[related_def] >> fs[related_def]
QED

Theorem sim_crash:
  (∀v. vat_tree (roots v)) ∧ related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ⇒
  related roots
    (c with node :=
       (v =+ c.node v with <| cpos := roots v; cursor := 0; sent := 0; cur := NONE |>)
       c.node) m
Proof
  strip_tac >> qspecl_then [`v`,`roots`,`c`,`m`] match_mp_tac sim_silent >>
  simp[upd, ninv_def] >> simp[Once mrun_cases]
QED

Theorem sim_jget_journal:
  related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ∧
  (c.node v).cpos = Vis (ExtCall «jget», cf, b) k ∧
  (c.node v).cursor < LENGTH (c.node v).journal ⇒
  related roots
    (c with node :=
       (v =+ c.node v with
               <| cpos := k (INR (SND (EL (c.node v).cursor (c.node v).journal)));
                  cursor := (c.node v).cursor + 1 |>) c.node) m
Proof
  strip_tac >> drule_all related_node >> strip_tac >>
  drule_all ninv_jget >> strip_tac >>
  qpat_x_assum `∀n. n < LENGTH _ ⇒ _` (qspec_then `(c.node v).cursor` mp_tac) >>
  simp[] >> strip_tac >>
  qspecl_then [`v`,`roots`,`c`,`m`] match_mp_tac sim_silent >> simp[upd, ninv_def] >>
  simp[TAKE_EL_SNOC, SNOC_APPEND, EL_MAP] >>
  qpat_x_assum `mrun _ (TAKE _ _) _ _` (mp_tac o MATCH_MP mrun_jget_snoc) >>
  simp[]
QED

Theorem sim_jget_live:
  related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ∧
  (c.node v).cpos = Vis (ExtCall «jget», cf, b) k ∧
  ¬((c.node v).cursor < LENGTH (c.node v).journal) ∧
  LENGTH r0 = LENGTH b ∧ HD r0 ≠ 1w ⇒
  related roots
    (c with node := (v =+ c.node v with cpos := k (INR r0)) c.node) m
Proof
  strip_tac >> drule_all related_node >> strip_tac >>
  drule_all ninv_jget >> strip_tac >>
  `(c.node v).cursor = LENGTH (c.node v).journal` by decide_tac >>
  drule_all mrun_left >>
  simp[DROP_LENGTH_TOO_LONG] >> simp[Once mrun_cases] >> strip_tac >>
  `vat_tree (Vis (ExtCall «jget»,[],b) k : 'r vtree)` by metis_tac[] >>
  qspecl_then [`v`,`roots`,`c`,`m`] match_mp_tac sim_silent >> simp[upd, ninv_def] >>
  disj2_tac >> qexists_tac `r0` >> simp[]
QED

Theorem sim_recv:
  related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ∧
  (c.node v).cpos = Vis (ExtCall «recv», cf, rb) rk ∧
  i < LENGTH (c.spool u) ∧ dest (EL i (c.spool u)) = v ∧
  (∀w. ¬MEM (u,i) (MAP FST (c.node w).journal)) ⇒
  related roots
    (c with node :=
       (v =+ c.node v with
               <| cpos := rk (INR (x :: TL (rec_of u i (EL i (c.spool u)))));
                  cur := SOME (u,i) |>) c.node) m
Proof
  strip_tac >> drule_all related_node >> strip_tac >>
  drule_all ninv_recv >> strip_tac >>
  qspecl_then [`v`,`roots`,`c`,`m`] match_mp_tac sim_silent >> simp[upd, ninv_def] >>
  qexists_tac `rb` >> simp[] >> TRY (qexists_tac `x` >> simp[])
QED

Theorem sim_jput:
  related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ∧
  (c.node v).cpos = Vis (ExtCall «jput», rcd, []) jk ∧
  (c.node v).cur = SOME (u,i) ⇒
  ∃m2. mstep (Dlv v u i) m m2 ∧
       related roots
         (c with node :=
            (v =+ c.node v with
                    <| cpos := jk (INR []);
                       journal := (c.node v).journal ++ [((u,i),rcd)];
                       cursor := LENGTH (c.node v).journal + 1;
                       cur := NONE |>) c.node) m2
Proof
  strip_tac >> drule_all related_node >> strip_tac >>
  drule_all ninv_jput >> strip_tac >>
  qabbrev_tac `m2 = m with <| pos := (v =+ k (INR rcd)) m.pos;
                              hist := (v =+ m.hist v ++ [(u,i)]) m.hist |>` >>
  `mstep (Dlv v u i) m m2` by (simp[mstep_cases, Abbr `m2`] >> metis_tac[]) >>
  `minv roots m2` by (irule minv_step >> metis_tac[]) >>
  `mrun (roots v) (MAP SND (c.node v).journal ++ [rcd]) (c.spool v) (k (INR rcd))` by
    (qpat_x_assum `mrun _ _ _ _` (mp_tac o MATCH_MP mrun_jget_snoc) >> simp[]) >>
  qexists_tac `m2` >> simp[] >>
  qspecl_then [`v`,`roots`,`c`,`m`] match_mp_tac related_intro >>
  simp[Abbr `m2`, upd, recs_snoc, ninv_def, TAKE_LENGTH_TOO_LONG] >>
  rpt strip_tac >> gvs[]
QED

Theorem sim_emit_old:
  related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ∧
  (c.node v).cpos = Vis (ExtCall «emit», x, []) k ∧
  (c.node v).sent < LENGTH (c.spool v) ⇒
  related roots
    (c with <| node := (v =+ c.node v with <| cpos := k (INR []);
                                             sent := (c.node v).sent + 1 |>) c.node;
               spool := if (c.node v).sent < LENGTH (c.spool v) then c.spool
                        else (v =+ c.spool v ++ [x]) c.spool |>) m
Proof
  strip_tac >> drule_all related_node >> strip_tac >>
  drule_all ninv_emit >> strip_tac >>
  drule_all mrun_left >> simp[Once mrun_cases] >> strip_tac >>
  TRY (gvs[DROP_NIL] >> NO_TAC) >>
  drule drop_cons >> strip_tac >>
  qspecl_then [`v`,`roots`,`c`,`m`] match_mp_tac sim_silent >> simp[upd, ninv_def] >>
  simp[TAKE_EL_SNOC, SNOC_APPEND] >>
  qpat_x_assum `mrun _ (TAKE _ _) _ _` (mp_tac o MATCH_MP mrun_emit_snoc) >>
  simp[]
QED

Theorem sim_emit_new:
  related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ∧
  (c.node v).cpos = Vis (ExtCall «emit», x, []) k ∧
  ¬((c.node v).sent < LENGTH (c.spool v)) ⇒
  ∃m2. mstep (Emt v) m m2 ∧
       related roots
         (c with <| node := (v =+ c.node v with <| cpos := k (INR []);
                                                  sent := (c.node v).sent + 1 |>) c.node;
                    spool := if (c.node v).sent < LENGTH (c.spool v) then c.spool
                             else (v =+ c.spool v ++ [x]) c.spool |>) m2
Proof
  strip_tac >> drule_all related_node >> strip_tac >>
  drule_all ninv_emit >> strip_tac >>
  `(c.node v).sent = LENGTH (c.spool v)` by decide_tac >>
  drule_all mrun_left >> simp[Once mrun_cases] >> strip_tac >>
  qabbrev_tac `m2 = m with <| pos := (v =+ k (INR [])) m.pos;
                              out := (v =+ m.out v ++ [x]) m.out |>` >>
  `mstep (Emt v) m m2` by (simp[mstep_cases, Abbr `m2`] >> metis_tac[]) >>
  `minv roots m2` by (irule minv_step >> metis_tac[]) >>
  `mrun (roots v) (MAP SND (c.node v).journal) (c.spool v ++ [x]) (k (INR []))` by
    (qpat_x_assum `mrun _ (TAKE _ _) _ _` (mp_tac o MATCH_MP mrun_emit_snoc) >>
     simp[TAKE_LENGTH_TOO_LONG]) >>
  `recs ((v =+ c.spool v ++ [x]) c.spool) (MAP FST (c.node v).journal) =
   recs c.spool (MAP FST (c.node v).journal)` by
    (irule recs_grow >> rw[upd] >> metis_tac[related_valid]) >>
  qexists_tac `m2` >> simp[] >>
  qspecl_then [`v`,`roots`,`c`,`m`] match_mp_tac related_intro >>
  simp[Abbr `m2`, upd, ninv_def, TAKE_LENGTH_TOO_LONG] >> rw[]
QED

Theorem cluster_step:
  (∀v. vat_tree (roots v)) ∧ related roots (c:'r clu) m ∧ cstep roots c c2 ⇒
  ∃m2. (m2 = m ∨ ∃l. mstep l m m2) ∧ related roots c2 m2
Proof
  strip_tac >>
  qpat_x_assum `cstep _ _ _`
    (strip_assume_tac o SIMP_RULE bool_ss [Once cstep_cases]) >>
  rpt BasicProvers.VAR_EQ_TAC
  >- metis_tac[sim_inject]
  >- metis_tac[sim_jget_journal]
  >- metis_tac[sim_jget_live]
  >- metis_tac[sim_recv]
  >- (Cases_on `id` >> metis_tac[sim_jput])
  >- (Cases_on `(c.node v).sent < LENGTH (c.spool v)` >>
      metis_tac[sim_emit_old, sim_emit_new])
  >- metis_tac[sim_crash]
QED

Theorem msteps_refl[local]:
  msteps (m:'r sys) m
Proof
  simp[msteps_def]
QED

Theorem msteps_snoc[local]:
  msteps a b ∧ mstep l b (c:'r sys) ⇒ msteps a c
Proof
  rw[msteps_def] >> irule (cj 2 RTC_RULES_RIGHT1) >> metis_tac[]
QED

Theorem cluster_refines_from:
  (∀v. vat_tree (roots v)) ∧ related roots (c0:'r clu) m0 ∧
  RTC (cstep roots) c0 c ⇒
  ∃m. msteps m0 m ∧ related roots c m
Proof
  `∀c0 c. RTC (cstep roots) c0 (c:'r clu) ⇒
          (∀v. vat_tree (roots v)) ⇒
          ∀m0. related roots c0 m0 ⇒ ∃m. msteps m0 m ∧ related roots c m`
    suffices_by metis_tac[] >>
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >> rw[]
  >- metis_tac[msteps_refl] >>
  `∃m. msteps m0 m ∧ related roots c m` by metis_tac[] >>
  `∃m2. (m2 = m ∨ ∃l. mstep l m m2) ∧ related roots c' m2` by
    metis_tac[cluster_step] >>
  metis_tac[msteps_snoc]
QED

Theorem cluster_refines:
  (∀v. vat_tree (roots v)) ∧ RTC (cstep roots) (cinit roots) (c:'r clu) ⇒
  ∃m. reach roots m ∧ m.out = c.spool ∧ ∀v. m.hist v = MAP FST (c.node v).journal
Proof
  strip_tac >> drule related_init >> strip_tac >>
  drule_all cluster_refines_from >> strip_tac >>
  qexists_tac `m` >> fs[reach_def, related_def]
QED

Theorem restored_related:
  (∀v. vat_tree (roots v)) ∧ minv roots (m:'r sys) ∧ m.out = c.spool ∧
  (∀v. m.hist v = MAP FST (c.node v).journal) ∧
  (∀v. MAP SND (c.node v).journal = recs c.spool (m.hist v)) ∧
  (∀v. (c.node v).cpos = roots v ∧ (c.node v).cursor = 0 ∧ (c.node v).sent = 0 ∧
       (c.node v).cur = NONE) ⇒
  related roots (c:'r clu) m
Proof
  strip_tac >> fs[related_def, ninv_def] >> simp[Once mrun_cases]
QED

(* ---------- the converse: the cluster can do whatever the machine does ---------- *)

Theorem cs_inject[local]:
  cstep roots (c:'r clu) (c with spool := (usr =+ c.spool usr ++ [x]) c.spool)
Proof
  metis_tac[cstep_rules]
QED

Theorem cs_jget_journal[local]:
  v ≠ usr ∧ (c.node v).cpos = Vis (ExtCall «jget», cf, b) k ∧
  (c.node v).cursor < LENGTH (c.node v).journal ⇒
  cstep roots (c:'r clu)
    (c with node :=
       (v =+ c.node v with
               <| cpos := k (INR (SND (EL (c.node v).cursor (c.node v).journal)));
                  cursor := (c.node v).cursor + 1 |>) c.node)
Proof
  metis_tac[cstep_rules]
QED

Theorem cs_jget_live[local]:
  v ≠ usr ∧ (c.node v).cpos = Vis (ExtCall «jget», cf, b) k ∧
  ¬((c.node v).cursor < LENGTH (c.node v).journal) ∧
  LENGTH r0 = LENGTH b ∧ HD r0 ≠ 1w ⇒
  cstep roots (c:'r clu)
    (c with node := (v =+ c.node v with cpos := k (INR r0)) c.node)
Proof
  metis_tac[cstep_rules]
QED

Theorem cs_recv[local]:
  v ≠ usr ∧ (c.node v).cpos = Vis (ExtCall «recv», cf, rb) rk ∧ LENGTH rb = 64 ∧
  i < LENGTH (c.spool u) ∧ dest (EL i (c.spool u)) = v ∧
  (∀w. ¬MEM (u,i) (MAP FST (c.node w).journal)) ⇒
  cstep roots (c:'r clu)
    (c with node :=
       (v =+ c.node v with
               <| cpos := rk (INR (x :: TL (rec_of u i (EL i (c.spool u)))));
                  cur := SOME (u,i) |>) c.node)
Proof
  metis_tac[cstep_rules]
QED

Theorem cs_jput[local]:
  v ≠ usr ∧ (c.node v).cpos = Vis (ExtCall «jput», rcd, []) jk ∧
  (c.node v).cur = SOME (u,i) ⇒
  cstep roots (c:'r clu)
    (c with node :=
       (v =+ c.node v with
               <| cpos := jk (INR []);
                  journal := (c.node v).journal ++ [((u,i),rcd)];
                  cursor := LENGTH (c.node v).journal + 1;
                  cur := NONE |>) c.node)
Proof
  metis_tac[cstep_rules]
QED

Theorem cs_emit[local]:
  v ≠ usr ∧ (c.node v).cpos = Vis (ExtCall «emit», x, []) k ⇒
  cstep roots (c:'r clu)
    (c with <| node := (v =+ c.node v with <| cpos := k (INR []);
                                             sent := (c.node v).sent + 1 |>) c.node;
               spool := if (c.node v).sent < LENGTH (c.spool v) then c.spool
                        else (v =+ c.spool v ++ [x]) c.spool |>)
Proof
  metis_tac[cstep_rules]
QED

Theorem cs_crash[local]:
  v ≠ usr ⇒
  cstep roots (c:'r clu)
    (c with node :=
       (v =+ c.node v with <| cpos := roots v; cursor := 0; sent := 0; cur := NONE |>)
       c.node)
Proof
  metis_tac[cstep_rules]
QED

Theorem rtc_cons[local]:
  cstep roots a b ∧ RTC (cstep roots) b c ⇒ RTC (cstep roots) a (c:'r clu)
Proof
  metis_tac[RTC_RULES]
QED

Theorem rtc_snoc[local]:
  RTC (cstep roots) a b ∧ cstep roots b c ⇒ RTC (cstep roots) a (c:'r clu)
Proof
  metis_tac[RTC_RULES_RIGHT1]
QED

(* a replaying node reaches the machine's position: one cluster step for each
   step of what is left of the machine's run *)
Theorem replay_catchup:
  ∀p Jr gr q. mrun p Jr gr q ⇒
    ∀roots m v cl.
         related roots (cl:'r clu) (m:'r sys) ∧ v ≠ usr ∧ (cl.node v).cpos = p ∧
         DROP (cl.node v).cursor (MAP SND (cl.node v).journal) = Jr ∧
         DROP (cl.node v).sent (cl.spool v) = gr ∧ m.pos v = q ⇒
      ∃c2. RTC (cstep roots) cl c2 ∧ related roots c2 m ∧
           (c2.node v).cpos = m.pos v ∧
           LENGTH (c2.node v).journal ≤ (c2.node v).cursor ∧
           LENGTH (c2.spool v) ≤ (c2.node v).sent
Proof
  ho_match_mp_tac mrun_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (qexists_tac `cl` >> gvs[DROP_NIL])
  >- (rpt gen_tac >> strip_tac >> drule drop_cons >> strip_tac >>
      `cstep roots cl
         (cl with <| node := (v =+ cl.node v with <| cpos := k (INR []);
                                 sent := (cl.node v).sent + 1 |>) cl.node;
                     spool := if (cl.node v).sent < LENGTH (cl.spool v) then cl.spool
                              else (v =+ cl.spool v ++ [out]) cl.spool |>)` by
        metis_tac[cs_emit] >>
      qmatch_asmsub_abbrev_tac `cstep roots cl c1` >>
      `related roots c1 m` by metis_tac[sim_emit_old] >>
      first_x_assum (qspecl_then [`roots`,`m`,`v`,`c1`] mp_tac) >>
      impl_tac >- simp[Abbr `c1`, upd] >>
      strip_tac >> qexists_tac `c2` >> simp[] >> metis_tac[rtc_cons])
  >- (rpt gen_tac >> strip_tac >> drule drop_cons >> strip_tac >>
      `(cl.node v).cursor < LENGTH (cl.node v).journal` by fs[] >>
      `EL (cl.node v).cursor (MAP SND (cl.node v).journal) =
       SND (EL (cl.node v).cursor (cl.node v).journal)` by
        (irule EL_MAP >> simp[]) >>
      `cstep roots cl
         (cl with node :=
            (v =+ cl.node v with
               <| cpos := k (INR (SND (EL (cl.node v).cursor (cl.node v).journal)));
                  cursor := (cl.node v).cursor + 1 |>) cl.node)` by
        metis_tac[cs_jget_journal] >>
      qmatch_asmsub_abbrev_tac `cstep roots cl c1` >>
      `related roots c1 m` by metis_tac[sim_jget_journal] >>
      first_x_assum (qspecl_then [`roots`,`m`,`v`,`c1`] mp_tac) >>
      impl_tac >- (simp[Abbr `c1`, upd] >> metis_tac[]) >>
      strip_tac >> qexists_tac `c2` >> simp[] >> metis_tac[rtc_cons])
QED

Theorem catchup:
  (∀v. vat_tree (roots v)) ∧ related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ⇒
  ∃c2. RTC (cstep roots) c c2 ∧ related roots c2 m ∧
       (c2.node v).cpos = m.pos v ∧
       LENGTH (c2.node v).journal ≤ (c2.node v).cursor ∧
       LENGTH (c2.spool v) ≤ (c2.node v).sent
Proof
  strip_tac >>
  `cstep roots c
     (c with node :=
        (v =+ c.node v with <| cpos := roots v; cursor := 0; sent := 0; cur := NONE |>)
        c.node)` by metis_tac[cs_crash] >>
  qmatch_asmsub_abbrev_tac `cstep roots c c1` >>
  `related roots c1 m` by metis_tac[sim_crash] >>
  `mrun (roots v) (MAP SND (c.node v).journal) (c.spool v) (m.pos v)` by
    metis_tac[related_node] >>
  drule replay_catchup >> disch_then (qspecl_then [`roots`,`m`,`v`,`c1`] mp_tac) >>
  impl_tac >- simp[Abbr `c1`, upd] >>
  strip_tac >> qexists_tac `c2` >> simp[] >> metis_tac[rtc_cons]
QED

Theorem related_caught[local]:
  related roots (c:'r clu) (m:'r sys) ∧ v ≠ usr ∧ (c.node v).cpos = m.pos v ⇒
  vat_tree (m.pos v)
Proof
  strip_tac >> drule_all related_node >> strip_tac >>
  fs[ninv_def] >> gvs[]
QED

Theorem complete_dlv[local]:
  (∀v. vat_tree (roots v)) ∧ related roots (c:'r clu) m ∧ mstep (Dlv v u i) m m2 ⇒
  ∃c2. RTC (cstep roots) c c2 ∧ related roots c2 m2
Proof
  strip_tac >>
  `v ≠ usr ∧ ∃b k. m.pos v = Vis (ExtCall «jget», [], b) k ∧
     i < LENGTH (m.out u) ∧ dest (EL i (m.out u)) = v ∧
     ∀w. ¬MEM (u,i) (m.hist w)` by (fs[mstep_cases] >> metis_tac[]) >>
  drule_all catchup >> strip_tac >>
  `m.out = c2.spool ∧ ∀w. m.hist w = MAP FST (c2.node w).journal` by
    metis_tac[related_node] >>
  `vat_tree (Vis (ExtCall «jget», [], b) k : 'r vtree)` by
    metis_tac[related_caught] >>
  `LENGTH b = 64` by metis_tac[vt_jget] >>
  qabbrev_tac `r0 = 0w :: REPLICATE 63 (0w:word8)` >>
  `LENGTH r0 = 64 ∧ HD r0 ≠ 1w` by simp[Abbr `r0`] >>
  drule_all vat_jget_live >> strip_tac >>
  first_x_assum (qspecl_then [`1w`,`TL (rec_of u i (EL i (c2.spool u)))`] mp_tac) >>
  simp[rec_len] >> strip_tac >>
  `¬((c2.node v).cursor < LENGTH (c2.node v).journal)` by decide_tac >>
  `(c2.node v).cpos = Vis (ExtCall «jget», [], b) k` by metis_tac[] >>
  `cstep roots c2 (c2 with node := (v =+ c2.node v with cpos := k (INR r0)) c2.node)` by
    metis_tac[cs_jget_live] >>
  qmatch_asmsub_abbrev_tac `cstep roots c2 c3` >>
  `related roots c3 m` by metis_tac[sim_jget_live] >>
  `c3.spool = c2.spool ∧ (∀w. (c3.node w).journal = (c2.node w).journal) ∧
   (c3.node v).cpos = Vis (ExtCall «recv», [], r0) k2` by
    (simp[Abbr `c3`, upd] >> rw[]) >>
  `cstep roots c3
     (c3 with node :=
        (v =+ c3.node v with
           <| cpos := k2 (INR (1w :: TL (rec_of u i (EL i (c3.spool u)))));
              cur := SOME (u,i) |>) c3.node)` by
    (irule cs_recv >> simp[] >> metis_tac[]) >>
  qmatch_asmsub_abbrev_tac `cstep roots c3 c4` >>
  `related roots c4 m` by
    (qunabbrev_tac `c4` >> irule sim_recv >> simp[] >> metis_tac[]) >>
  `(c4.node v).cpos =
     Vis (ExtCall «jput», 1w :: TL (rec_of u i (EL i (c2.spool u))), []) k3 ∧
   (c4.node v).cur = SOME (u,i)` by simp[Abbr `c4`, upd] >>
  `cstep roots c4
     (c4 with node :=
        (v =+ c4.node v with
           <| cpos := k3 (INR []);
              journal := (c4.node v).journal ++
                         [((u,i), 1w :: TL (rec_of u i (EL i (c2.spool u))))];
              cursor := LENGTH (c4.node v).journal + 1;
              cur := NONE |>) c4.node)` by metis_tac[cs_jput] >>
  qmatch_asmsub_abbrev_tac `cstep roots c4 c5` >>
  `∃m3. mstep (Dlv v u i) m m3 ∧ related roots c5 m3` by metis_tac[sim_jput] >>
  `m3 = m2` by metis_tac[mstep_det] >>
  qexists_tac `c5` >> gvs[] >> metis_tac[rtc_snoc]
QED

Theorem cluster_complete:
  (∀v. vat_tree (roots v)) ∧ related roots (c:'r clu) m ∧ mstep l m m2 ⇒
  ∃c2. RTC (cstep roots) c c2 ∧ related roots c2 m2
Proof
  Cases_on `l` >> strip_tac
  >- metis_tac[sim_inject, cs_inject, mstep_det, RTC_SINGLE]
  >- (rename1 `Emt v` >>
      `v ≠ usr ∧ ∃x k. m.pos v = Vis (ExtCall «emit», x, []) k` by
        (fs[mstep_cases] >> metis_tac[]) >>
      drule_all catchup >> strip_tac >>
      `¬((c2.node v).sent < LENGTH (c2.spool v))` by decide_tac >>
      `(c2.node v).cpos = Vis (ExtCall «emit», x, []) k` by metis_tac[] >>
      metis_tac[cs_emit, sim_emit_new, mstep_det, rtc_snoc])
  >- metis_tac[complete_dlv]
QED
