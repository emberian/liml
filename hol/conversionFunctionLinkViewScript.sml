Theory conversionFunctionLinkView
Ancestors
  conversionFunctionLinkSyntax conversionSource list pair arithmetic

Datatype:
  cf_state = <| cf_live : 's list ;
                cf_path : (cf_ref # 'a # 's # 's) list ;
                cf_fuel : num |>
End

Datatype:
  cf_status = CFOK | CFNoCut cf_ref | CFPaused cf_ref 'a
            | CFRefused cf_ref 'a 'e
End

(* Each success grows the live prefix by one. The source address of an
   archived event is read at the depth just before that success. *)
Definition cfl_path_def[simp]:
  cfl_path n m [] = [] /\
  cfl_path n m ((ph,op,origin,next)::es) =
    (cfl_decode (PRE n) m ph,op,origin,next)::cfl_path (PRE n) m es
End

Definition cfl_view_def:
  cfl_view m st =
    let n = LENGTH st.cs_history - m in
      <| cf_live := TAKE n st.cs_history ;
         cf_path := cfl_path n m st.cs_path ;
         cf_fuel := st.cs_fuel |>
End

Definition cfl_status_def[simp]:
  cfl_status n m CSOK = CFOK /\
  cfl_status n m (CSNoCut ph) = CFNoCut (cfl_decode n m ph) /\
  cfl_status n m (CSPaused ph op) = CFPaused (cfl_decode n m ph) op /\
  cfl_status n m (CSRefused ph op e) = CFRefused (cfl_decode n m ph) op e
End

Definition cfl_result_def:
  cfl_result m (status,st) =
    (cfl_status (LENGTH st.cs_history - m) m status, cfl_view m st)
End

Theorem cfl_view_seed[simp]:
  cfl_view (LENGTH pool)
    <| cs_history := live ++ pool; cs_path := path; cs_fuel := fuel |> =
  <| cf_live := live; cf_path := cfl_path (LENGTH live) (LENGTH pool) path;
     cf_fuel := fuel |>
Proof
  simp[cfl_view_def,TAKE_APPEND1]
QED

Theorem cfl_result_seed[simp]:
  cfl_result (LENGTH pool)
    (status,<| cs_history := live ++ pool; cs_path := path; cs_fuel := fuel |>) =
  (cfl_status (LENGTH live) (LENGTH pool) status,
   <| cf_live := live; cf_path := cfl_path (LENGTH live) (LENGTH pool) path;
      cf_fuel := fuel |>)
Proof
  simp[cfl_result_def]
QED
