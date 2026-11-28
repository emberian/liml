Theory chartSafetyFrames
Ancestors interactionResidentParts interactionResidentWords list pair

Definition csw_get_states_def:
  csw_get_states = ird_list
    (ird_pair ird_word (ird_pair ird_bit (ird_list (ird_pair ird_bit (ird_list ird_word)))))
End
Definition csw_put_states_def:
  csw_put_states = iwr_list
    (iwr_pair iwr_word (iwr_pair iwr_bit (iwr_list (iwr_pair iwr_bit (iwr_list iwr_word)))))
End
Definition csw_get_charts_def:
  csw_get_charts = ird_list (ird_list (ird_pair ird_word (ird_pair ird_word (ird_list ird_word))))
End
Definition csw_put_charts_def:
  csw_put_charts = iwr_list (iwr_list (iwr_pair iwr_word (iwr_pair iwr_word (iwr_list iwr_word))))
End
Definition csw_get_cert_def:
  csw_get_cert =
    ird_pair (ird_list ird_word) (ird_pair (ird_list (ird_pair ird_word ird_word))
                                           (ird_list (ird_pair ird_word ird_word)))
End
Definition csw_put_cert_def:
  csw_put_cert =
    iwr_pair (iwr_list iwr_word) (iwr_pair (iwr_list (iwr_pair iwr_word iwr_word))
                                           (iwr_list (iwr_pair iwr_word iwr_word)))
End
Definition csw_packet_def:
  csw_packet states charts = 1n :: (csw_put_states states ++ csw_put_charts charts)
End
Definition csw_check_packet_def:
  csw_check_packet states charts cert =
     2n :: (csw_put_states states ++ csw_put_charts charts ++ csw_put_cert cert)
End
Definition csw_dispatch_def:
  csw_dispatch solve check [] = [] /\
  csw_dispatch solve check (opn::rest) =
    if opn = 0n then (if NULL rest then [31n;1] else [])
    else
      case ird_pair csw_get_states csw_get_charts rest of
        NONE => []
      | SOME ((states,charts),tail) =>
          if opn = 1 then (if NULL tail then solve states charts else [])
          else if opn = 2 then
            (case csw_get_cert tail of
               SOME (cert,[]) => [if check states charts cert then 1 else 0]
             | _ => [])
          else []
End

val pair_exact = fn a => fn b => MATCH_MP ird_pair_exact (CONJ a b);
val list_exact = MATCH_MP ird_list_exact;
val word = ird_word_exact;
val bit = ird_bit_exact;
val row = list_exact word;
val pairs = list_exact (pair_exact word word);

Theorem csw_states_exact:
  ird_exact csw_get_states csw_put_states
Proof
  rw[csw_get_states_def,csw_put_states_def] >>
  ACCEPT_TAC (list_exact (pair_exact word (pair_exact bit (list_exact (pair_exact bit row)))))
QED
Theorem csw_charts_exact:
  ird_exact csw_get_charts csw_put_charts
Proof
  rw[csw_get_charts_def,csw_put_charts_def] >>
  ACCEPT_TAC (list_exact (list_exact (pair_exact word (pair_exact word row))))
QED
Theorem csw_cert_exact:
  ird_exact csw_get_cert csw_put_cert
Proof
  rw[csw_get_cert_def,csw_put_cert_def] >>
  ACCEPT_TAC (pair_exact row (pair_exact pairs pairs))
QED
Theorem csw_args_exact:
  ird_exact (ird_pair csw_get_states csw_get_charts) (iwr_pair csw_put_states csw_put_charts)
Proof ACCEPT_TAC (pair_exact csw_states_exact csw_charts_exact)
QED

Theorem csw_dispatch_packet:
  csw_dispatch solve check (csw_packet states charts) = solve states charts
Proof
  ‘ird_pair csw_get_states csw_get_charts (csw_put_states states ++ csw_put_charts charts) =
     SOME ((states,charts),[])’ by simp[csw_args_exact |> REWRITE_RULE [ird_exact_def],iwr_pair_def] >>
  simp[csw_dispatch_def,csw_packet_def]
QED
Theorem csw_dispatch_check_packet:
  csw_dispatch solve check (csw_check_packet states charts cert) =
  [if check states charts cert then 1 else 0]
Proof
  ‘ird_pair csw_get_states csw_get_charts (csw_put_states states ++ csw_put_charts charts ++ csw_put_cert cert) =
     SOME ((states,charts),csw_put_cert cert)’ by simp[csw_args_exact |> REWRITE_RULE [ird_exact_def],iwr_pair_def] >>
  ‘csw_get_cert (csw_put_cert cert) = SOME (cert,[])’ by simp[csw_cert_exact |> REWRITE_RULE [ird_exact_def]] >>
  simp[csw_dispatch_def,csw_check_packet_def]
QED
