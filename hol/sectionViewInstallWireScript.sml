Theory sectionViewInstallWire
Ancestors sectionViewInstall sectionViewWire interactionResidentParts list option pair arithmetic

(* Both flags are encoded in one word. The optional private selector and its
   public alias occupy three words, with a unique encoding for absence. *)
Definition svi_get_bit_def:
  svi_get_bit ((n:num)::xs) = (if n = 0 then SOME (F,xs)
                               else if n = 1 then SOME (T,xs) else NONE) /\
  svi_get_bit [] = NONE
End
Definition svi_put_bit_def:
  svi_put_bit b = [if b then 1n else 0]
End

Theorem svi_bit_exact:
  ird_exact svi_get_bit svi_put_bit
Proof simp[ird_exact_def] >> Cases >> simp[svi_get_bit_def] >>
      Cases_on `v` >> rw[svi_get_bit_def,svi_put_bit_def] >> gvs[]
QED

Definition svi_get_origin_def:
  svi_get_origin ((tag:num)::tok::alias::xs) =
    (if tag = 1 then SOME (SOME(tok,alias),xs)
     else if tag = 0 /\ tok = 0 /\ alias = 0 then SOME (NONE,xs) else NONE) /\
  svi_get_origin _ = NONE
End
Definition svi_put_origin_def:
  svi_put_origin NONE = [0n;0;0] /\ svi_put_origin (SOME(tok,alias)) = [1;tok;alias]
End

Theorem svi_origin_exact:
  ird_exact svi_get_origin svi_put_origin
Proof
  simp[ird_exact_def] >> rpt gen_tac >> Cases_on `v` >>
  TRY (PairCases_on `x`) >> simp[svi_put_origin_def] >>
  Cases_on `xs` >> simp[svi_get_origin_def] >> Cases_on `t` >> simp[svi_get_origin_def] >>
  Cases_on `t'` >> rw[svi_get_origin_def] >> gvs[CONJ_ASSOC]
QED

Definition svi_get_body_def:
  svi_get_body =
    ird_pair ird_word (ird_pair svi_get_bit (ird_pair svi_get_bit
      (ird_pair (ird_list (ird_pair ird_word (ird_pair ird_word ird_word)))
       (ird_pair svi_get_origin (ird_list
         (ird_pair ird_word (ird_pair ird_word (ird_pair ird_word ird_word))))))))
End
Definition svi_put_body_def:
  svi_put_body =
    iwr_pair iwr_word (iwr_pair svi_put_bit (iwr_pair svi_put_bit
      (iwr_pair (iwr_list (iwr_pair iwr_word (iwr_pair iwr_word iwr_word)))
       (iwr_pair svi_put_origin (iwr_list
         (iwr_pair iwr_word (iwr_pair iwr_word (iwr_pair iwr_word iwr_word))))))))
End

Theorem svi_body_exact:
  ird_exact svi_get_body svi_put_body
Proof
  rewrite_tac[svi_get_body_def,svi_put_body_def] >>
  rpt (irule ird_pair_exact >> conj_tac ORELSE irule ird_list_exact) >>
  simp[ird_word_exact,svi_bit_exact,svi_origin_exact]
QED

Definition svi_decode_def:
  svi_decode (2::xs) =
    (case svi_get_body xs of
       SOME ((name,read,selected,rows,origin,hops),[]) =>
         if (selected \/ rows = []) /\ svi_valid rows hops
         then SOME (name,read,selected,rows,origin,hops) else NONE
     | _ => NONE) /\
  svi_decode _ = NONE
End

Definition svi_packet_def:
  svi_packet name read selected rows origin hops =
    2n::svi_put_body (name,read,selected,rows,origin,hops)
End

Definition svi_reply_def:
  svi_reply (name,row) = 1n::name::svw_put_row row
End

Definition svi_service_def:
  svi_service xs =
    case svi_decode xs of NONE => [0]
    | SOME (name,read,selected,rows,origin,hops) =>
        svi_reply (svi_project name read selected rows origin hops)
End

Theorem svi_decode_exact:
  svi_decode xs = SOME (name,read,selected,rows,origin,hops) <=>
  svi_valid rows hops /\ (selected \/ rows = []) /\
  xs = svi_packet name read selected rows origin hops
Proof
  Cases_on `xs` >> simp[svi_decode_def,svi_packet_def] >>
  Cases_on `h = 2` >> gvs[svi_decode_def,svi_packet_def,AllCaseEqs(),EXISTS_PROD,
                            REWRITE_RULE [ird_exact_def] svi_body_exact] >> metis_tac[]
QED

Theorem svi_execute:
  svi_valid rows hops /\ (selected \/ rows = []) ==>
  svi_service (svi_packet name read selected rows origin hops) =
  svi_reply (svi_project name read selected rows origin hops)
Proof
  strip_tac >>
  `svi_decode (svi_packet name read selected rows origin hops) =
     SOME (name,read,selected,rows,origin,hops)` by simp[svi_decode_exact] >>
  simp[svi_service_def]
QED

Theorem svi_success_exact:
  svi_service xs = 1::payload <=>
   ?name read selected rows origin hops.
     svi_valid rows hops /\ (selected \/ rows = []) /\
     xs = svi_packet name read selected rows origin hops /\
     svi_reply (svi_project name read selected rows origin hops) = 1::payload
Proof
  simp[svi_service_def,AllCaseEqs(),EXISTS_PROD,svi_decode_exact] >> metis_tac[]
QED

Theorem svi_refusal_exact:
  svi_service xs = [0] <=>
   ~?name read selected rows origin hops.
     svi_valid rows hops /\ (selected \/ rows = []) /\
     xs = svi_packet name read selected rows origin hops
Proof
  pure_rewrite_tac[GSYM svi_decode_exact] >>
  `!pr. svi_reply pr <> [0]` by (simp[FORALL_PROD,svi_reply_def]) >>
  Cases_on `svi_decode xs` >> simp[svi_service_def] >>
  PairCases_on `x` >> simp[]
QED

Theorem svi_decode_packet_suffix:
  svi_decode (svi_packet name read selected rows origin hops ++ suffix) =
  if suffix = [] /\ svi_valid rows hops /\ (selected \/ rows = [])
  then SOME (name,read,selected,rows,origin,hops) else NONE
Proof
  `svi_get_body (svi_put_body (name,read,selected,rows,origin,hops) ++ suffix) =
     SOME ((name,read,selected,rows,origin,hops),suffix)` by
    simp[REWRITE_RULE [ird_exact_def] svi_body_exact] >>
  Cases_on `suffix` >> simp[svi_packet_def,svi_decode_def] >> rw[] >> gvs[]
QED

Theorem svi_reply_injective:
  svi_reply left = svi_reply right <=> left = right
Proof
  PairCases_on `left` >> PairCases_on `right` >> simp[svi_reply_def] >>
  `!r. svw_get_row (svw_put_row r) = SOME (r,[])` by
     simp[REWRITE_RULE [ird_exact_def] svw_row_exact] >>
  metis_tac[option_CLAUSES,PAIR_EQ]
QED

Theorem svi_projection_observations:
  svi_valid rows hops /\ (selected \/ rows = []) /\
  svi_valid rows' hops' /\ (selected' \/ rows' = []) ==>
  ((svi_service (svi_packet name read selected rows origin hops) =
    svi_service (svi_packet name' read' selected' rows' origin' hops')) <=>
   svi_project name read selected rows origin hops =
   svi_project name' read' selected' rows' origin' hops')
Proof strip_tac >> simp[svi_execute,svi_reply_injective]
QED
