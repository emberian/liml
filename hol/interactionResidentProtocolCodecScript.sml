Theory interactionResidentProtocolCodec
Ancestors interactionResidentProtocol interactionResidentWords interactionResidentParts
          interactionResident list option alist pair arithmetic

(* The public format orders alternatives by lexicographic comparison of
   their complete encoded descriptors, including mode, count, tags and arities. *)
Definition rrpc_less_def:
  rrpc_less ([]:num list) ys = (ys <> []) /\
  rrpc_less (x::xs) [] = F /\
  rrpc_less (x::xs) (y::ys) = (x < y \/ x = y /\ rrpc_less xs ys)
End
Definition rrpc_ordered_def:
  rrpc_ordered [] = T /\ rrpc_ordered [x] = T /\
  rrpc_ordered (x::y::rest) =
    (rrpc_less (iwr_port (FST x)) (iwr_port (FST y)) /\ rrpc_ordered (y::rest))
End
Definition rrpc_sized_def:
  rrpc_sized (port,targets:num list) <=> LENGTH (rrp_arms port) = LENGTH targets
End
Definition rrpc_good_def:
  rrpc_good count row <=>
    rrpc_ordered row /\ EVERY (λ(port,targets).
      rrpc_sized (port,targets) /\ ALL_DISTINCT (MAP FST (rrp_arms port)) /\
      EVERY (λw. w < count) targets) row
End
Definition rrpc_valid_def:
  rrpc_valid pub <=> pub <> [] /\ EVERY (rrpc_good (LENGTH pub)) pub
End

(* Each arm contributes exactly one successor world, without a second count. *)
Definition rrpc_put_choice_def:
  rrpc_put_choice (port,targets) = iwr_port port ++ targets
End
Definition rrpc_get_choice_def:
  rrpc_get_choice xs =
    case ird_port xs of NONE => NONE | SOME (port,ys) =>
      case ird_many ird_word (LENGTH (rrp_arms port)) ys of
        NONE => NONE | SOME (targets,rest) => SOME ((port,targets),rest)
End
Definition rrpc_put_def:
  rrpc_put pub = 1n :: iwr_list (iwr_list rrpc_put_choice) pub
End
Definition rrpc_get_def:
  rrpc_get [] = NONE /\
  rrpc_get (v::xs) = if v <> 1n then NONE else
    case ird_list (ird_list rrpc_get_choice) xs of NONE => NONE | SOME (pub,rest) =>
      if rrpc_valid pub then SOME (pub,rest) else NONE
End
Definition rrpc_put_cert_def:
  rrpc_put_cert rel = iwr_list (iwr_pair iwr_word iwr_word) rel
End
Definition rrpc_get_cert_def:
  rrpc_get_cert xs = ird_list (ird_pair ird_word ird_word) xs
End
Definition rrpc_closed_def:
  rrpc_closed xs = case rrpc_get xs of SOME (p,[]) => SOME p | _ => NONE
End
Definition rrpc_closed_cert_def:
  rrpc_closed_cert xs = case rrpc_get_cert xs of SOME (r,[]) => SOME r | _ => NONE
End

Theorem rrpc_get_cert_exact:
  ird_exact rrpc_get_cert rrpc_put_cert
Proof
  simp[rrpc_get_cert_def,rrpc_put_cert_def,Once ird_exact_def] >>
  metis_tac[ird_exact_def,ird_list_exact,ird_pair_exact,ird_word_exact]
QED

(* A successful prefix read certifies the value and leaves the caller's
   suffix at exactly the next word. The element codec may be partial. *)
Definition rrpc_prefix_def:
  rrpc_prefix ok get put <=>
    !xs v rest. get xs = SOME (v,rest) <=> ok v /\ xs = put v ++ rest
End

Theorem rrpc_many_exact:
  rrpc_prefix ok get put ==>
  !n xs vs rest. ird_many get n xs = SOME (vs,rest) <=>
    LENGTH vs = n /\ EVERY ok vs /\ xs = FLAT (MAP put vs) ++ rest
Proof
  strip_tac >> Induct >- (rpt gen_tac >> Cases_on `vs` >> simp[ird_many_def]) >>
  rpt gen_tac >> Cases_on `vs` >>
  simp[ird_many_def,AllCaseEqs(),EXISTS_PROD] >> fs[rrpc_prefix_def] >>
  metis_tac[APPEND_ASSOC]
QED

Theorem rrpc_list_exact:
  rrpc_prefix ok get put ==> rrpc_prefix (EVERY ok) (ird_list get) (iwr_list put)
Proof
  disch_then (assume_tac o MATCH_MP rrpc_many_exact) >>
  simp[rrpc_prefix_def] >> Cases >> simp[ird_list_def,iwr_list_def] >> metis_tac[]
QED

Triviality rrpc_words_flat:
  !xs. FLAT (MAP iwr_word xs) = xs
Proof Induct >> simp[iwr_word_def]
QED

Triviality rrpc_choice_exact:
  rrpc_prefix rrpc_sized rrpc_get_choice rrpc_put_choice
Proof
  simp[rrpc_prefix_def,FORALL_PROD,rrpc_sized_def,rrpc_get_choice_def,
       rrpc_put_choice_def,AllCaseEqs(),EXISTS_PROD,
       REWRITE_RULE [ird_exact_def] ird_port_exact,
       MATCH_MP ird_many_exact ird_word_exact,rrpc_words_flat] >>
  metis_tac[APPEND_ASSOC]
QED

Triviality rrpc_valid_sized:
  rrpc_valid pub ==> EVERY (EVERY rrpc_sized) pub
Proof simp[rrpc_valid_def,rrpc_good_def,EVERY_MEM,FORALL_PROD] >> metis_tac[]
QED

Theorem rrpc_get_exact:
  !xs pub rest. rrpc_get xs = SOME (pub,rest) <=>
    rrpc_valid pub /\ xs = rrpc_put pub ++ rest
Proof
  Cases >> simp[rrpc_get_def,rrpc_put_def,AllCaseEqs(),EXISTS_PROD,
      REWRITE_RULE [rrpc_prefix_def] (MATCH_MP rrpc_list_exact
        (MATCH_MP rrpc_list_exact rrpc_choice_exact))] >>
  metis_tac[rrpc_valid_sized]
QED

Theorem rrpc_closed_exact:
  rrpc_closed xs = SOME pub <=> rrpc_valid pub /\ xs = rrpc_put pub
Proof
  simp[rrpc_closed_def,AllCaseEqs(),EXISTS_PROD,rrpc_get_exact]
QED

Theorem rrpc_closed_cert_exact:
  rrpc_closed_cert xs = SOME rel <=> xs = rrpc_put_cert rel
Proof
  simp[rrpc_closed_cert_def,AllCaseEqs(),EXISTS_PROD,
       REWRITE_RULE [ird_exact_def] rrpc_get_cert_exact]
QED

