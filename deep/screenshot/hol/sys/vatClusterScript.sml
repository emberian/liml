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
