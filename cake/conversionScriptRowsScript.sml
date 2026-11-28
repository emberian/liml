Theory conversionScriptRows
Ancestors
  conversionSourceCode conversionSource capsuleWire capsuleWords natFrames
  list option pair arithmetic

(* The surrounding batch binds the end of each instruction. Action payloads
   have their own decoder, so this layer preserves the complete payload. *)
Definition csw_block_def:
  csw_block (xs:num list) = LENGTH xs :: xs
End

Definition csw_get_block_def:
  csw_get_block [] = NONE /\
  csw_get_block (n::ws) = take_fields n ws
End

Theorem csw_get_block_exact:
  csw_get_block ws = SOME (xs,rest) <=> ws = csw_block xs ++ rest
Proof
  Cases_on `ws` >> simp[csw_get_block_def,csw_block_def] >>
  metis_tac[take_fields_sound,take_fields_append]
QED

Theorem csw_block_round[simp]:
  csw_get_block (csw_block xs ++ rest) = SOME (xs,rest)
Proof simp[csw_get_block_exact]
QED

Definition csw_batch_def:
  csw_batch rows = LENGTH rows :: FLAT (MAP csw_block rows)
End

Definition csw_get_batch_def:
  csw_get_batch ws = oi_read_block csw_get_block ws
End

Theorem csw_get_batch_exact:
  csw_get_batch ws = SOME (xs,rest) <=> ws = csw_batch xs ++ rest
Proof
  REWRITE_TAC[csw_get_batch_def,csw_batch_def,GSYM oi_write_block_def] >>
  irule oi_block_exact >> simp[csw_get_block_exact]
QED

Theorem csw_batch_round[simp]:
  csw_get_batch (csw_batch xs ++ rest) = SOME (xs,rest)
Proof simp[csw_get_batch_exact]
QED

Definition csw_phase_def:
  csw_phase 0 = CSNow /\
  csw_phase (SUC i) = CSPast i
End

Definition csw_phase_num_def:
  csw_phase_num CSNow = 0 /\
  csw_phase_num (CSPast i) = SUC i
End

Theorem csw_phase_round[simp]:
  csw_phase (csw_phase_num ph) = ph /\
  csw_phase_num (csw_phase n) = n
Proof Cases_on `ph` >> Cases_on `n` >> simp[csw_phase_def,csw_phase_num_def]
QED

Definition csw_put_row_def:
  csw_put_row (CSCAct ph op) = 0 :: csw_phase_num ph :: op /\
  csw_put_row (CSCGuard ph ix v n) = [1;csw_phase_num ph;ix;v;n] /\
  csw_put_row (CSCJump n) = [2;n]
End

Definition csw_get_row_def:
  csw_get_row [] = NONE /\
  csw_get_row (tag::ws) =
    if tag = 0 then
      (case ws of p::op => SOME (CSCAct (csw_phase p) op) | _ => NONE)
    else if tag = 1 then
      (case ws of [p;ix;v;n] => SOME (CSCGuard (csw_phase p) ix v n) | _ => NONE)
    else if tag = 2 then
      (case ws of [n] => SOME (CSCJump n) | _ => NONE)
    else NONE
End

Theorem csw_row_round[simp]:
  csw_get_row (csw_put_row ins) = SOME ins
Proof Cases_on `ins` >> simp[csw_put_row_def,csw_get_row_def]
QED

Theorem csw_get_row_exact:
  csw_get_row ws = SOME ins <=> ws = csw_put_row ins
Proof
  reverse eq_tac >- simp[csw_row_round] >>
  Cases_on `ws` >> simp[csw_get_row_def] >>
  rw[] >> gvs[AllCaseEqs(),csw_put_row_def]
QED

Definition csw_get_list_def:
  csw_get_list read [] = SOME [] /\
  csw_get_list read (x::xs) =
    case read x of NONE => NONE | SOME y =>
      case csw_get_list read xs of NONE => NONE | SOME ys => SOME (y::ys)
End

Theorem csw_get_list_round:
  (!x. get (put x) = SOME x) ==>
  !xs. csw_get_list get (MAP put xs) = SOME xs
Proof strip_tac >> Induct >> simp[csw_get_list_def]
QED

Theorem csw_get_list_exact:
  (!w x. get w = SOME x <=> w = put x) ==>
  !ws xs. csw_get_list get ws = SOME xs <=> ws = MAP put xs
Proof
  strip_tac >> Induct >> rpt gen_tac >> Cases_on `xs` >>
  simp[csw_get_list_def,AllCaseEqs()]
QED
