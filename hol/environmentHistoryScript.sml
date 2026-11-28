Theory environmentHistory
Ancestors
  derivedQueryDagReads derivedQueryCitation derivedQueryHeightStage derivedQueryHeight
  scopedOperationProgram list option pair pred_set arithmetic

(* A local grant has already selected a receiving primitive alias. Its
   signature must match the producer. The elaborated producer key carries
   source, name, argument type, result type, and the actual argument word. *)
Datatype:
  eh_reply = EHRefused | EHParked | EHValue num (num list)
End

Definition eh_payload_def:
  eh_payload tag rows proof =
    case qdr_read tag rows 0 proof QDRConclusion of
      SOME (QDRNat statement,_) =>
        (case qdr_lookup tag rows statement of
           SOME (QCStatement conclusion) => SOME (conclusion,statement)
         | _ => NONE)
    | _ => NONE
End

Theorem eh_grounded:
  qc_unique tag (set rows) /\ qc_realizes tag (set rows) n (QCNode s origin kids) proof ==>
    eh_payload tag rows proof = SOME (s,tag (QCStatement s))
Proof
  strip_tac >>
  `qdr_read tag rows 0 proof QDRConclusion =
   SOME (QDRNat (tag (QCStatement s)),[0;proof])` by
    metis_tac[qdr_tree_read,qdr_column_def] >>
  Cases_on `n` >> fs[qc_realizes_def,qc_held_def,qc_statement_def] >>
  simp[eh_payload_def,qdr_lookup_local]
QED

(* seals names only the immutable archive that the receiving issuer admitted.
   'marker' interprets the host's LIML.history/1 origin word. *)
Definition eh_read_def:
  eh_read marker tag localWorld seals rows world root wanted A B argument =
    if world <> localWorld then EHRefused else
    case seals world root of NONE => EHRefused | SOME (branch,revision,proof) =>
    if wanted <> proof then EHRefused else
    case eh_payload tag (rows world root) proof of NONE => EHRefused
    | SOME (((src,name,X,Y,x),v),statement) =>
       if X <> A \/ Y <> B \/ ~so_value X x \/ ~so_value Y v then EHRefused
       else if x <> argument then EHParked
       else EHValue v [world;root;marker;branch;revision;statement;proof]
End

Theorem eh_singleton:
  seals world root = SOME (branch,revision,proof) /\
  qc_unique tag (set (rows world root)) /\
  qc_realizes tag (set (rows world root)) h
     (QCNode ((src,name,X,Y,x),v) origin kids) proof /\ so_value X x /\ so_value Y v ==>
  eh_read marker tag localWorld seals rows world root wanted A B argument =
    if localWorld <> world \/ wanted <> proof \/ A <> X \/ B <> Y then EHRefused
    else if argument <> x then EHParked
    else EHValue v [world;root;marker;branch;revision;
                    tag (QCStatement ((src,name,X,Y,x),v));proof]
Proof
  strip_tac >> drule_all eh_grounded >> strip_tac >> rw[eh_read_def] >> gvs[]
QED

Theorem eh_seal_local:
  seals world root = seals' world root /\ rows world root = rows' world root ==>
  eh_read marker tag localWorld seals rows world root wanted A B argument =
  eh_read marker tag localWorld seals' rows' world root wanted A B argument
Proof simp[eh_read_def]
QED

(* Recover precisely the producer assumptions that require current authority
   if the very same derivation is to be regrafted. Preserve repetitions and
   order even though the final validity test can inspect every row separately. *)
Definition eh_demands_def:
  eh_demands prim (QCNode s origin kids) =
    (if prim s then [(s,origin)] else eh_children prim kids) /\
  eh_children prim [] = [] /\
  eh_children prim (t::ts) = eh_demands prim t ++ eh_children prim ts
End

Triviality eh_children_every:
  !kids. EVERY P (eh_children prim kids) <=>
         !t. MEM t kids ==> EVERY P (eh_demands prim t)
Proof Induct >> simp[eh_demands_def,EVERY_APPEND] >> metis_tac[]
QED

Theorem eh_current_support:
  !n t. qh_at prim old body n t ==>
    (qh_at prim current body n t <=>
     EVERY (λ(s,origin). current s origin) (eh_demands prim t))
Proof
  Induct >> Cases >> simp[qh_at_def,eh_demands_def] >>
  rw[] >> fs[eh_children_every,EVERY_MEM] >> metis_tac[]
QED

Theorem eh_live_regraft:
  qhs_eval prim old step entry obs n k = SOME tree ==>
  (qhs_eval prim current step entry obs n k = SOME tree <=>
   !key v origin. MEM ((key,v),origin) (eh_demands (λs. prim (FST s)) tree) ==>
                  current key = SOME (v,origin))
Proof
  simp[qhs_rank] >> strip_tac >>
  drule (GEN_ALL eh_current_support) >>
  disch_then (qspec_then `qhs_pin current` mp_tac) >>
  simp[EVERY_MEM,FORALL_PROD,qhs_pin_def]
QED

(* Two possible receiving cuts have exactly the same historical read and
   opposite live claims. This is a completed producer and a resolved proof;
   no fake seal, unfinished derivation, or uninhabited signature is needed. *)
Theorem eh_past_without_live:
  let key = (src,name,X,Y,x);
      t = QCNode (key,v) origin []
  in seals world root = SOME (branch,revision,proof) /\
     qc_unique tag (set (rows world root)) /\ qc_realizes tag (set (rows world root)) h t proof /\
     so_value X x /\ so_value Y v ==>
    eh_read marker tag world seals rows world root proof X Y x =
       EHValue v [world;root;marker;branch;revision;tag (QCStatement (key,v));proof] /\
    qhs_eval (λk. T) (λk. SOME (v,origin)) step entry obs n key = SOME t /\
    qhs_eval (λk. T) (λk. NONE) step entry obs n key = NONE
Proof
  simp_tac pure_ss [LET_THM] >> strip_tac >>
  drule_all eh_grounded >> strip_tac >> simp[eh_read_def,qhs_eval_def,qhs_cut_def]
QED

(* Membership somewhere inside the archive cannot give a proper subproof the
   authority of its sealed root. *)
Theorem eh_wrong_root:
  seals world root = SOME (branch,revision,certified) /\ wanted <> certified ==>
  eh_read marker tag localWorld seals rows world root wanted A B argument = EHRefused
Proof rw[eh_read_def]
QED

(* A replacement supplier can reproduce the same conclusion and result.
   Recording a different origin changes the proof, even under one common
   collision check and at a key whose decoded payload is exactly the same. *)
Theorem eh_same_value_new_proof:
  origin <> newer /\ qc_unique tag pool /\
  qc_realizes tag pool n (QCNode (k,v) origin []) prior /\
  qc_realizes tag pool m (QCNode (k,v) newer []) fresh ==>
    prior <> fresh /\
    qhs_eval (λk. T) (λk. SOME (v,newer)) step entry obs depth k =
        SOME (QCNode (k,v) newer []) /\
    qhs_eval (λk. T) (λk. SOME (v,newer)) step entry obs depth k <>
        SOME (QCNode (k,v) origin [])
Proof
  strip_tac >> simp[qhs_eval_def,qhs_cut_def] >>
  metis_tac[qc_tree_exact,DB.fetch "derivedQueryCitation" "qc_tree_11"]
QED

Theorem eh_live_depth:
  qhs_eval prim old step entry obs n k = SOME tree ==>
  (qhs_eval prim current step entry obs m k = SOME tree <=>
   qh_height (λs. prim (FST s)) tree <= m /\
   !key v origin. MEM ((key,v),origin) (eh_demands (λs. prim (FST s)) tree) ==>
                  current key = SOME (v,origin))
Proof
  strip_tac >> drule eh_live_regraft >>
  disch_then (qspec_then `current` mp_tac) >>
  fs[qhs_exact_stage] >> metis_tac[]
QED

(* If the receiving source completes at any stage, the checked reference
   agrees precisely when all the old primitive values AND origins survive. *)
Theorem eh_live_reference:
  qhs_eval prim old step entry obs n k = SOME oldTree /\
  qhs_eval prim current step entry obs m k = SOME newTree /\
  qc_unique tag pool /\ qc_realizes tag pool p oldTree prior /\
  qc_realizes tag pool q newTree fresh ==>
  (prior = fresh <=>
   !key v origin. MEM ((key,v),origin) (eh_demands (λs. prim (FST s)) oldTree) ==>
                  current key = SOME (v,origin))
Proof
  strip_tac >>
  `prior = fresh <=> oldTree = newTree` by metis_tac[qc_tree_exact] >>
  `qhs_eval prim current step entry obs n k = SOME oldTree <=>
   !key v origin. MEM ((key,v),origin) (eh_demands (λs. prim (FST s)) oldTree) ==>
                 current key = SOME (v,origin)` by metis_tac[eh_live_regraft] >>
  simp[] >> eq_tac
  >- (strip_tac >> gvs[qhs_exact_stage]) >>
  metis_tac[qhs_same_cut]
QED
