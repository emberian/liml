signature holeFutureExportLib =
sig
  type source = {arity : int, context : Term.term, values : Term.term,
                 protocol : Term.term, slots : Term.term, base : Term.term}
  (* The archive has no receiver facts. packet is its concrete application
     at this particular base. accepted proves hfw_wire packet = response.
     archive_eq and packet_eq retain the source and the checked framing. *)
  type export = {archive : Term.term, packet : Term.term, response : Term.term,
                 archive_eq : Thm.thm, packet_eq : Thm.thm, accepted : Thm.thm}

  (* Exact decimal natural words, suitable for a JSON archive field. *)
  val ARCHIVE_JSON : export -> string
  val REQUEST_JSON : export -> string

  (* Explicit positive proposal. seed and branches are closed HOL num lists.
     Returns NONE when the selected receiving vat rejects the proposal. *)
  val POSITIVE : source -> {seed : Term.term, branches : Term.term} -> export option

  (* Generate the positive selectors from the archived guards. A zero seed
     proposes their common residue; the recipient checks the finished words. *)
  val POSITIVE_AUTO : source -> export option

  datatype result =
      Unadmitted of Thm.thm
    | NoCompletion of Thm.thm
    | Stable of {witness : Term.term, proof : Thm.thm, certificate : export option}
    | Distinguished of {left : Term.term, right : Term.term, gift : Term.term,
                        left_screen : Term.term, right_screen : Term.term,
                        proof : Thm.thm, least : Thm.thm, certificate : export}
  (* Classify over all length-arity words. branches are positive selectors
     to try at the solver's witness; Stable retains the native kernel proof
     even when those selectors do not suffice for the portable checker.
     Arithmetic outside the resident solver's fragment can raise HOL_ERR. *)
  val FUTURE : source -> {branches : Term.term} -> result
  (* Classify the source and synthesize selectors at the solver's witness. *)
  val FUTURE_AUTO : source -> result
end
