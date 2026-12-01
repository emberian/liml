-- The first system services.  A file is a resident in a vat of its own, so its contents are a
-- function of its journal and it has a history like anything else.  The store is the catalog.
-- The outbox performs an effect once however often it is asked (the node's side of T-ONCE).

interface File = { append : str -> int ; query read : unit -> str list ; query size : unit -> int ; prop name : str }
interface Store = { open : str -> ref File ; query names : unit -> str list }
interface Outbox = { effect : int * str -> bool ; query done : unit -> int list }

object file (name : str) : File = {
  state lines : str list = []
  on append s = (lines := lines @ [s]; List.length lines)
  on read () = lines
  on size () = List.length lines
}

object store (fcode : code file) : Store = {
  state files : (str * ref File) list = []
  on open name = case find files name of
      Some f => f
    | None => let f = (spawn fcode (name)).it in (files := put files name f; f)
  on names () = List.map (fn (n, f) => n) files
}

object outbox (world : ref Port) : Outbox = {
  state seen : int list = []
  on effect (id, bytes) =
    if List.exists (fn x => x = id) seen then False
    else (seen := id :: seen; tell world.cmd(bytes); True)
  on done () = seen
}
