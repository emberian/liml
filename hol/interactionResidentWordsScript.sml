Theory interactionResidentWords
Ancestors interactionResidentParts interactionResident list option pair arithmetic

(* Invalid mode words fail at the boundary. *)
Definition ird_bit_def:
  ird_bit ([]:num list) = NONE /\
  ird_bit (x::xs) = if x = 0 then SOME (F,xs)
                     else if x = 1 then SOME (T,xs) else NONE
End
Definition iwr_bit_def:
  iwr_bit b = [if b then 1n else 0n]
End
Theorem ird_bit_exact:
  ird_exact ird_bit iwr_bit
Proof
  simp[ird_exact_def] >> Cases >> Cases >> simp[ird_bit_def,iwr_bit_def] >> rw[] >> gvs[]
QED

Definition ird_wrap_def:
  ird_wrap make get xs =
    case get xs of NONE => NONE | SOME (v,rest) => SOME (make v,rest)
End
Triviality ird_wrap_some:
  ird_wrap make get xs = SOME (v,rest) <=>
  ?a. v = make a /\ get xs = SOME (a,rest)
Proof simp[ird_wrap_def,AllCaseEqs(),EXISTS_PROD] >> metis_tac[]
QED

Definition ird_port_def:
  ird_port xs = ird_wrap (λ(n,b,fields). RRPort n b fields)
    (ird_pair ird_word (ird_pair ird_bit (ird_list (ird_pair ird_word ird_word)))) xs
End
Definition iwr_port_def:
  iwr_port (RRPort n b fields) = iwr_word n ++ iwr_bit b ++ iwr_list (iwr_pair iwr_word iwr_word) fields
End

Definition ird_node_def:
  ird_node xs = ird_wrap (λ(n,b,branches). RRNode n b branches)
    (ird_pair ird_word (ird_pair ird_bit (ird_list (ird_pair ird_word (ird_pair ird_word ird_word))))) xs
End
Definition iwr_node_def:
  iwr_node (RRNode n b branches) = iwr_word n ++ iwr_bit b ++
    iwr_list (iwr_pair iwr_word (iwr_pair iwr_word iwr_word)) branches
End

Definition ird_view_def:
  ird_view xs = ird_wrap (λ(n,routes). RRView n routes)
    (ird_pair ird_word (ird_list (ird_pair ird_word (ird_pair ird_word ird_word)))) xs
End
Definition iwr_view_def:
  iwr_view (RRView n routes) = iwr_word n ++
    iwr_list (iwr_pair iwr_word (iwr_pair iwr_word iwr_word)) routes
End

Definition ird_msg_def:
  ird_msg xs = ird_wrap (λ(p,t,body). RRMsg p t body)
    (ird_pair ird_port (ird_pair ird_word (ird_list ird_word))) xs
End
Definition iwr_msg_def:
  iwr_msg (RRMsg p t body) = iwr_port p ++ iwr_word t ++ iwr_list iwr_word body
End

Definition ird_code_def:
  ird_code xs = ird_list ird_node xs
End
Definition iwr_code_def:
  iwr_code code = iwr_list iwr_node code
End
Definition ird_wire_def:
  ird_wire xs = ird_list (ird_list (ird_pair ird_word ird_view)) xs
End
Definition iwr_wire_def:
  iwr_wire wire = iwr_list (iwr_list (iwr_pair iwr_word iwr_view)) wire
End
Definition ird_stack_def:
  ird_stack xs = ird_list ird_wire xs
End
Definition iwr_stack_def:
  iwr_stack stack = iwr_list iwr_wire stack
End

(* Compose the component prefix theorems; each wrapper just chooses a
   datatype constructor after all its fields have been consumed. *)
val pair_exact = fn a => fn b => MATCH_MP ird_pair_exact (CONJ a b);
val list_exact = MATCH_MP ird_list_exact;
val word = ird_word_exact;
val edge = pair_exact word word;
val triple = pair_exact word edge;
val fields_exact = SIMP_RULE (srw_ss()) [ird_exact_def,iwr_pair_def];

val wrap_proof = fn get => fn put => fn fields =>
  simp[ird_exact_def] >> rpt gen_tac >> Cases_on `v` >>
  simp[get,put,ird_wrap_some,EXISTS_PROD,fields_exact fields,iwr_pair_def,APPEND_ASSOC];

Theorem ird_port_exact:
  ird_exact ird_port iwr_port
Proof wrap_proof ird_port_def iwr_port_def (pair_exact word (pair_exact ird_bit_exact (list_exact edge)))
QED
Theorem ird_node_exact:
  ird_exact ird_node iwr_node
Proof wrap_proof ird_node_def iwr_node_def (pair_exact word (pair_exact ird_bit_exact (list_exact triple)))
QED
Theorem ird_view_exact:
  ird_exact ird_view iwr_view
Proof wrap_proof ird_view_def iwr_view_def (pair_exact word (list_exact triple))
QED
Theorem ird_msg_exact:
  ird_exact ird_msg iwr_msg
Proof wrap_proof ird_msg_def iwr_msg_def (pair_exact ird_port_exact (pair_exact word (list_exact word)))
QED
Theorem ird_code_exact:
  ird_exact ird_code iwr_code
Proof mp_tac (list_exact ird_node_exact) >> simp[ird_code_def,iwr_code_def,ird_exact_def]
QED
Theorem ird_wire_exact:
  ird_exact ird_wire iwr_wire
Proof mp_tac (list_exact (list_exact (pair_exact word ird_view_exact))) >> simp[ird_wire_def,iwr_wire_def,ird_exact_def]
QED
Theorem ird_stack_exact:
  ird_exact ird_stack iwr_stack
Proof mp_tac (list_exact ird_wire_exact) >> simp[ird_stack_def,iwr_stack_def,ird_exact_def]
QED
