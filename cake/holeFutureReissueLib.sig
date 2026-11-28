signature holeFutureReissueLib =
sig
  datatype role = Ordinary | Framed

  (* archive is the new literal natural-word archive. packet is its literal
     application at this cut, before the opcode. accepted proves that the
     translated vat closure called with 37::packet or 38::packet returns [1]. *)
  type issue = {archive : Term.term, packet : Term.term, decision : Thm.thm,
                packet_eq : Thm.thm, accepted : Thm.thm}
  datatype result = Rejected of Thm.thm | Joined of Thm.thm | Issued of issue

  (* cut : (num # num # num) list; archive : num list. Both must be closed.
     Each verdict proves the sender operation on the arguments as supplied. *)
  val REISSUE : role -> {cut : Term.term, archive : Term.term} -> result

  (* Given an earlier issue's decision theorem, move its payload to a new
     cut. direct proves the same verdict on the original archive;
     composition equates the two applications before either is evaluated. *)
  val RECHECK : role -> {cut : Term.term, issued : Thm.thm} ->
                {result : result, composition : Thm.thm, direct : Thm.thm}
end
