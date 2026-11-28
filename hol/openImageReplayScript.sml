Theory openImageReplay
Ancestors
  openImage frontierReplay list alist option pair arithmetic

(* A preserved prefix follows the archived and edited controls independently.
   The current reader must attest exactly the archived (answer, clock-bit) at
   each question. Neither control needs to visit the other's addresses. *)
Definition oe_prefix_def:
  oe_prefix old new facts p r pre u v <=>
    oi_pc old p pre = SOME u /\ oi_pc new r pre = SOME v /\
    af_valid (ALOOKUP facts) pre
End

Definition oe_changed_def:
  oe_changed old new u v q a <=>
    oi_advance old u q a = NONE \/ oi_advance new v q a = NONE
End

(* Classify the next unaccepted event at the two cuts. If either control
   changes its question the saved reply is unusable even if its evidence
   has independently gone stale. *)
Definition oe_front_def:
  (oe_front old new facts u v j [] z <=> z = OILoaded u v) /\
  (oe_front old new facts u v j ((q,a,b)::tail) z <=>
    (oe_changed old new u v q a /\ z = OIChanged j) \/
    (~oe_changed old new u v q a /\ ALOOKUP facts q <> SOME (a,b) /\ z = OIRevoked j))
End

Definition oe_explains_def:
  oe_explains old new facts p r n tape z pre <=>
    ?tail u v. tape = pre ++ tail /\ oe_prefix old new facts p r pre u v /\
               oe_front old new facts u v (n + LENGTH pre) tail z
End

Triviality oe_empty:
  oe_explains old new facts p r n t z [] <=> oe_front old new facts p r n t z
Proof simp[oe_explains_def,oe_prefix_def,oi_pc_def,af_valid_def]
QED

Triviality oe_cons:
  oi_advance old p q a = SOME u /\ oi_advance new r q a = SOME v /\
  ALOOKUP facts q = SOME (a,b) ==>
  (oe_explains old new facts p r n ((q,a,b)::t) z ((q,a,b)::kept) <=>
   oe_explains old new facts u v (SUC n) t z kept)
Proof
  strip_tac >> simp[oe_explains_def,oe_prefix_def,oi_pc_def,af_valid_def,ADD_CLAUSES]
QED

Triviality oe_load_sound:
  !t p r n. oe_explains old new facts p r n t
    (FST (oi_load old new facts p r n t)) (SND (oi_load old new facts p r n t))
Proof
  Induct >- simp[oi_load_def,oe_empty,oe_front_def] >>
  rpt gen_tac >> PairCases_on `h` >>
  Cases_on `oi_advance old p h0 h1` >> Cases_on `oi_advance new r h0 h1` >>
  simp[oi_load_def,oe_empty,oe_front_def,oe_changed_def] >>
  Cases_on `ALOOKUP facts h0 = SOME (h1,h2)` >>
  simp[oi_load_def,oe_empty,oe_front_def,oe_changed_def] >>
  Cases_on `oi_load old new facts x x' (SUC n) t` >> simp[oe_cons] >>
  first_x_assum (qspecl_then [`x`,`x'`,`SUC n`] mp_tac) >> simp[] >> metis_tac[oe_cons]
QED

Theorem oe_splice:
  !pre p r n u v. oe_prefix old new facts p r pre u v ==>
    oi_load old new facts p r n (pre ++ tail) =
      let (z,kept) = oi_load old new facts u v (n + LENGTH pre) tail
      in (z,pre ++ kept)
Proof
  Induct >- (simp[oe_prefix_def,oi_pc_def,af_valid_def] >> rw[] >>
               Cases_on `oi_load old new facts p r n tail` >> simp[]) >>
  rpt gen_tac >> PairCases_on `h` >>
  Cases_on `oi_advance old p h0 h1` >> Cases_on `oi_advance new r h0 h1` >>
  simp[oe_prefix_def,oi_pc_def,af_valid_def] >> strip_tac >>
  `oe_prefix old new facts x x' pre u v` by fs[oe_prefix_def,af_valid_def] >>
  first_x_assum drule_all >> disch_then (qspec_then `SUC n` mp_tac) >>
  simp[oi_load_def,ADD_CLAUSES] >>
  Cases_on `oi_load old new facts u v (SUC (n + LENGTH pre)) tail` >> simp[]
QED

Triviality oe_at_front:
  !t z. oe_front old new facts u v j t z ==> oi_load old new facts u v j t = (z,[])
Proof
  Cases >> simp[oe_front_def,oi_load_def] >> rpt gen_tac >> PairCases_on `h` >>
  Cases_on `oi_advance old u h0 h1` >> Cases_on `oi_advance new v h0 h1` >>
  simp[oe_front_def,oi_load_def,oe_changed_def] >> rw[] >> simp[]
QED

Theorem oe_load_exact:
  oi_load old new facts p r n t = (z,pre) <=>
  oe_explains old new facts p r n t z pre
Proof
  eq_tac >- (strip_tac >>
    qspecl_then [`t`,`p`,`r`,`n`] mp_tac oe_load_sound >> simp[]) >>
  rw[oe_explains_def] >> imp_res_tac oe_at_front >>
  drule oe_splice >> disch_then (qspecl_then [`tail`,`n`] mp_tac) >> simp[]
QED

Triviality oe_front_loaded:
  !t. oe_front old new fs p r j t (OILoaded u v) <=>
      t = [] /\ p = u /\ r = v
Proof Cases >> simp[oe_front_def] >> rpt gen_tac >> PairCases_on `h` >> simp[oe_front_def]
QED

Theorem oe_loaded_tape:
  oi_load old new fs p r n tape = (OILoaded u v,pre) <=>
  pre = tape /\ oe_prefix old new fs p r tape u v
Proof simp[oe_load_exact,oe_explains_def,oe_front_loaded] >> metis_tac[]
QED

Theorem oe_loaded:
  oi_load old new fs p r n tape = (OILoaded u v,tape) <=>
  oi_pc old p tape = SOME u /\ oi_pc new r tape = SOME v /\ af_valid (ALOOKUP fs) tape
Proof simp[oe_loaded_tape,oe_prefix_def]
QED

Triviality oe_front_changed:
  !t. oe_front old new fs p r j t (OIChanged k) <=>
      j = k /\ ?q a b tail. t = (q,a,b)::tail /\ oe_changed old new p r q a
Proof
  Cases >> simp[oe_front_def] >> rpt gen_tac >> PairCases_on `h` >>
  simp[oe_front_def] >> metis_tac[]
QED

Triviality oe_front_revoked:
  !t. oe_front old new fs p r j t (OIRevoked k) <=>
      j = k /\ ?q a b tail. t = (q,a,b)::tail /\ ~oe_changed old new p r q a /\
                              ALOOKUP fs q <> SOME (a,b)
Proof
  Cases >> simp[oe_front_def] >> rpt gen_tac >> PairCases_on `h` >>
  simp[oe_front_def] >> metis_tac[]
QED

Theorem oe_first_change:
  oi_load old new fs p r n tape = (OIChanged k,pre) <=>
  k = n + LENGTH pre /\
  ?u v q a b tail. tape = pre ++ (q,a,b)::tail /\
    oe_prefix old new fs p r pre u v /\ oe_changed old new u v q a
Proof pure_rewrite_tac[oe_load_exact,oe_explains_def,oe_front_changed] >> metis_tac[]
QED

Theorem oe_first_revocation:
  oi_load old new fs p r n tape = (OIRevoked k,pre) <=>
  k = n + LENGTH pre /\
  ?u v q a b tail. tape = pre ++ (q,a,b)::tail /\ oe_prefix old new fs p r pre u v /\
    ~oe_changed old new u v q a /\ ALOOKUP fs q <> SOME (a,b)
Proof pure_rewrite_tac[oe_load_exact,oe_explains_def,oe_front_revoked] >> metis_tac[]
QED

(* The middle image may use different entry and stop addresses. The final
   check uses the second receiving vat's evidence, which may have changed. *)
Theorem oe_reedit:
  oi_load old middle fs p r n tape = (OILoaded u v,tape) /\
  oi_load middle new gs r w j tape = (OILoaded v y,tape) ==>
  oi_load old new gs p w k tape = (OILoaded u y,tape)
Proof simp[oe_loaded]
QED

Theorem oe_revalidate:
  oi_load old new fs p r n tape = (OILoaded u v,tape) ==>
  (oi_load old new gs p r k tape = (OILoaded u v,tape) <=>
   !q a b. MEM (q,a,b) tape ==> ALOOKUP gs q = SOME (a,b))
Proof simp[oe_loaded,af_valid_mem,FORALL_PROD] >> metis_tac[]
QED

(* Record the transitions that the old code took. The old PC and the reply
   leading to the successor are both significant. A later occurrence of the
   same PC may exercise a different edge. *)
Definition oe_edges_def:
  oe_edges code p [] = [] /\
  oe_edges code p ((q,a,b)::rest) =
    case oi_advance code p q a of
      NONE => []
    | SOME v => (p,q,a,v)::oe_edges code v rest
End

Definition oe_edge_agrees_def:
  oe_edge_agrees edited reloc (p,q,a,v) <=>
    oi_advance edited (reloc p) q a = SOME (reloc v)
End

(* This checks every saved checkpoint, including the initial and terminal
   states. A code split can exercise only the arms present in this tape. *)
Definition oe_checkpoints_def:
  oe_checkpoints old edited reloc p t <=>
    !n. oi_pc edited (reloc p) (TAKE n t) =
        OPTION_MAP reloc (oi_pc old p (TAKE n t))
End

Triviality oe_single:
  oi_pc code p [(q,a,b)] = oi_advance code p q a
Proof
  Cases_on `oi_advance code p q a` >> simp[oi_pc_def]
QED

Triviality oe_checkpoint_step:
  oi_advance old p q a = SOME v ==>
  (oe_checkpoints old edited reloc p ((q,a,b)::t) <=>
   oi_advance edited (reloc p) q a = SOME (reloc v) /\
   oe_checkpoints old edited reloc v t)
Proof
  strip_tac >> pure_rewrite_tac[oe_checkpoints_def] >> eq_tac
  >- (strip_tac >>
      `oi_advance edited (reloc p) q a = SOME (reloc v)` by
        (first_x_assum (qspec_then `1` mp_tac) >> simp[oe_single]) >>
      simp[] >> gen_tac >>
      qpat_x_assum `!n. _` (qspec_then `SUC n` mp_tac) >> simp[oi_pc_def])
  >> strip_tac >> Cases_on `n` >> simp[oi_pc_def]
QED

Theorem oe_relocated_checkpoints:
  !t p u. oi_pc old p t = SOME u ==>
    (EVERY (oe_edge_agrees edited reloc) (oe_edges old p t) <=>
     oe_checkpoints old edited reloc p t)
Proof
  Induct >- simp[oe_edges_def,oe_checkpoints_def,oi_pc_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> Cases_on `oi_advance old p h0 h1` >>
  simp[oi_pc_def,oe_edges_def,oe_edge_agrees_def,oe_checkpoint_step] >> metis_tac[]
QED

Theorem oe_relocated_end:
  oi_pc old p t = SOME u /\
  EVERY (oe_edge_agrees edited reloc) (oe_edges old p t) ==>
  oi_pc edited (reloc p) t = SOME (reloc u)
Proof
  strip_tac >> `oe_checkpoints old edited reloc p t` by metis_tac[oe_relocated_checkpoints] >>
  fs[oe_checkpoints_def] >> first_x_assum (qspec_then `LENGTH t` mp_tac) >> simp[]
QED

Theorem oe_relocation_composes:
  oe_checkpoints old middle f p t /\ oe_checkpoints middle edited g (f p) t ==>
  oe_checkpoints old edited (g o f) p t
Proof
  simp[oe_checkpoints_def] >> rpt strip_tac >>
  Cases_on `oi_pc old p (TAKE n t)` >> fs[] >> metis_tac[OPTION_MAP_DEF]
QED

(* The graph includes the terminal PC. This matters for an empty tape and
   for a tail that returns to a previously executed instruction. *)
Definition oe_pairs_def:
  oe_pairs old edited p r [] = [(p,r)] /\
  oe_pairs old edited p r ((q,a,b)::t) =
    (p,r)::case (oi_advance old p q a,oi_advance edited r q a) of
      (SOME u,SOME v) => oe_pairs old edited u v t
    | _ => []
End

Triviality oe_pairs_branch:
  oi_advance old p q a = SOME u /\ oi_advance edited r q a = SOME v /\
  (EVERY (λ(x,y). f x = y) (oe_pairs old edited u v t) <=>
   f u = v /\ oe_checkpoints old edited f u t) ==>
  (EVERY (λ(x,y). f x = y) (oe_pairs old edited p r ((q,a,b)::t)) <=>
   f p = r /\ oe_checkpoints old edited f p ((q,a,b)::t))
Proof
  strip_tac >> Cases_on `f p = r` >> fs[oe_pairs_def] >>
  imp_res_tac oe_checkpoint_step >> metis_tac[SOME_11]
QED

Theorem oe_pairs_character:
  !t p r u v. oi_pc old p t = SOME u /\ oi_pc edited r t = SOME v ==>
    (EVERY (λ(x,y). f x = y) (oe_pairs old edited p r t) <=>
     f p = r /\ oe_checkpoints old edited f p t)
Proof
  Induct >- simp[oe_pairs_def,oi_pc_def,oe_checkpoints_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >>
  Cases_on `oi_advance old p h0 h1` >> Cases_on `oi_advance edited r h0 h1` >>
  simp[oi_pc_def] >> metis_tac[oe_pairs_branch]
QED

Definition oe_functional_def:
  oe_functional graph <=>
    !p r s. MEM (p,r) graph /\ MEM (p,s) graph ==> r = s
End

Definition oe_rename_def:
  oe_rename graph other p =
    case ALOOKUP graph p of SOME r => r | NONE => other p
End

Theorem oe_lookup_graph:
  oe_functional graph <=>
  EVERY (λ(p,r). oe_rename graph other p = r) graph
Proof
  simp[oe_functional_def,EVERY_MEM,FORALL_PROD] >> eq_tac
  >- (rpt strip_tac >> Cases_on `ALOOKUP graph p_1`
      >- (fs[ALOOKUP_NONE,MEM_MAP,EXISTS_PROD] >> metis_tac[])
      >> simp[oe_rename_def] >> metis_tac[ALOOKUP_MEM])
  >> metis_tac[]
QED

(* A split or duplicated control state can make an independently valid edit
   impossible to describe by any single-valued PC renaming. The exact test
   is whether all revisits to each archived PC agree on its edited PC. *)
Theorem oe_rename_exists:
  oi_pc old p t = SOME u /\ oi_pc edited r t = SOME v ==>
  ((?f. f p = r /\ oe_checkpoints old edited f p t) <=>
   oe_functional (oe_pairs old edited p r t))
Proof
  strip_tac >> eq_tac
  >- (strip_tac >>
      `EVERY (λ(x,y). f x = y) (oe_pairs old edited p r t)` by
        metis_tac[oe_pairs_character] >>
      fs[oe_functional_def,EVERY_MEM,FORALL_PROD] >> metis_tac[])
  >> metis_tac[oe_pairs_character,oe_lookup_graph]
QED

Theorem oe_rename_synthesized:
  oi_pc old p t = SOME u /\ oi_pc edited r t = SOME v /\
  oe_functional (oe_pairs old edited p r t) ==>
  let f = oe_rename (oe_pairs old edited p r t) other in
  f p = r /\ oe_checkpoints old edited f p t
Proof
  simp[LET_THM] >> metis_tac[oe_pairs_character,oe_lookup_graph]
QED

Theorem oe_relocated_load:
  oi_pc old p tape = SOME u /\ af_valid (ALOOKUP fs) tape /\
  EVERY (oe_edge_agrees edited reloc) (oe_edges old p tape) ==>
  oi_load old edited fs p (reloc p) n tape = (OILoaded u (reloc u),tape)
Proof simp[oe_loaded] >> metis_tac[oe_relocated_end]
QED

(* A loaded image may split a visited old control address by its history.
   The loader still succeeds. A code-wide partial renaming is recoverable
   precisely when the graph observed on this particular tape is functional. *)
Theorem oe_loaded_rename:
  oi_load old edited fs p r n tape = (OILoaded u v,tape) ==>
  ((?f. f p = r /\ oe_checkpoints old edited f p tape) <=>
    oe_functional (oe_pairs old edited p r tape))
Proof simp[oe_loaded] >> metis_tac[oe_rename_exists]
QED
