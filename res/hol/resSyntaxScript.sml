(*
  UNBUILT (no HOL has been run on this file; see BUILD-QUEUE.md).

  Res: syntax, values, and the image (design/LANGUAGE.md sections 2, 3, 6.1
  and 7).  All of a program is one tree type, rexp: expressions, the members
  of an object, and declarations are nodes of it, so code as data is one
  value form (VAst) and every traversal is over one type.

  An image is a first-order term: no HOL function occurs in it.  Closures
  are an environment, a pattern and a body; a suspended strand is a control
  term and a stack of frames; code is syntax.
*)
Theory resSyntax
Ancestors
  mlstring integer resBase
Libs
  preamble

(* ---- types ---- *)

Datatype:
  rty = TyV num                           (* a unification variable (checker only) *)
      | TyC mlstring (rty list)           (* int, str, list, a declared datatype, 'a *)
      | TyFun rty rty
      | TyTup (rty list)                  (* TyTup [] is unit *)
      | TyRec ((mlstring # rty) list)
      | TyRef mlstring                    (* a capability to something speaking the interface *)
End

(* a selector of an interface: name, is it a query, argument type, reply type; or a property *)
Datatype:
  sigd = SSel mlstring bool rty rty
       | SProp mlstring rty
End

Datatype:
  rlit = LInt int | LStr mlstring
End

Datatype:
  rpat = PWild
       | PVar mlstring
       | PLit rlit
       | PCon mlstring (rpat list)        (* zero or one argument *)
       | PTup (rpat list)
End

(* What a node is.  The first group are strict operations on the values of
   the children; the second are members and declarations, which are not
   evaluated. *)
Datatype:
  ntag = NCon mlstring                    (* constructor, zero or one child *)
       | NTup
       | NRec (mlstring list)
       | NProj mlstring
       | NApp
       | NSeq
       | NRaise
       | NAssign mlstring                 (* a state field of this object *)
       | NPrim mlstring                   (* a library function fixed in the image *)
       | NAsk num mlstring                (* label; selector: [target; argument] *)
       | NAskV num                        (* [target; selector value; argument] *)
       | NTell mlstring
       | NTellV
       | NNew mlstring
       | NSpawn                           (* [code; constructor arguments ...] *)
       | NRestrict mlstring               (* [reference; tag] *)
       | NCheck mlstring                  (* [ast list] : code K or a diagnosis *)
       | NEval                            (* [ast; environment] : value *)
       | NCast rty                        (* a value at a type, checked when it runs *)
       | NSelf
       | NDefer
       | NSel mlstring mlstring           (* a selector as a value *)
       | NMState mlstring rty             (* state x : ty = child *)
       | NMFun mlstring (rpat list)        (* fun f p1 .. pn = child *)
       | NMOn mlstring mlstring rpat      (* on m p via x = child; «» for no via *)
       | NMAny rpat                       (* on _ p = child *)
       | NArm mlstring num rpat           (* arm m#l p = child: a case for suspension point l of handler m *)
       | NData mlstring (mlstring list) ((mlstring # rty list) list) bool   (* last: open *)
       | NExt mlstring mlstring (rty list)                                  (* datatype t += C of ty *)
       | NIface mlstring (sigd list)
       | NObject mlstring ((mlstring # rty) list) (mlstring list)           (* the children are members *)
End

Datatype:
  rexp = ELit rlit
       | EVar mlstring
       | ENode ntag (rexp list)
       | EFn rpat rexp
       | ELet rpat rexp rexp
       | ECase rexp ((rpat # rexp) list)
       | EHandle rexp ((rpat # rexp) list)
       | EHole mlstring rty               (* ?h : ty *)
       | EQuote rexp                      (* <| ... |> *)
       | EAnti rexp                       (* ~e inside a quotation *)
End

(* ---- values ---- *)

Datatype:
  rv = VInt int
     | VStr mlstring
     | VCon mlstring (rv list)            (* zero or one argument *)
     | VTup (rv list)
     | VRec ((mlstring # rv) list)
     | VClo ((mlstring # rv) list) rpat rexp
     | VFn mlstring (rv list)             (* a named function of the object or the program, with the
                                             arguments it has so far; resolved when it is applied *)
     | VRef (num list) num num mlstring   (* vat, facet, epoch, the interface it is held at *)
     | VSel mlstring mlstring
     | VAst rexp
     | VCode mlstring (rexp list)         (* checked declarations whose object is the named class *)
End

(* ---- the machine ---- *)

Datatype:
  fkind = KNode ntag | KQuote rexp
End

Datatype:
  rframe = FList fkind (rv list) ((mlstring # rv) list) (rexp list)
             (* values done (latest first), environment, children still to run *)
         | FLet ((mlstring # rv) list) rpat rexp
         | FCase ((mlstring # rv) list) ((rpat # rexp) list)
         | FHandle ((mlstring # rv) list) ((rpat # rexp) list)
End

Datatype:
  ctl = CExp ((mlstring # rv) list) rexp
      | CVal rv
      | CRaise rv
End

(* a logical message: target reference, selector, argument, reply slot *)
Datatype:
  msg = Msg rv mlstring rv (rv option)
End

Datatype:
  strand = <| sobj : num;                       (* the object it belongs to *)
              sctl : ctl;
              sstk : rframe list;
              sslot : rv option;                (* the reply it owes *)
              sflds : (mlstring # rv) list;     (* the object's fields in this segment *)
              souts : msg list;                 (* the sends of this segment, latest first *)
              shand : mlstring;                 (* the handler it runs *)
              stag : int;                       (* the tag of the facet the request came through *)
              slbl : num |>                     (* the label of its latest ask *)
End

Datatype:
  boxitem = BCall num mlstring rv (rv option)   (* facet used, selector, argument, slot *)
          | BResume num rv bool                 (* request, value, raise it *)
          | BRun rexp                           (* run this as a segment: state initialisers *)
End

Datatype:
  obj = <| ocls : mlstring;
           omems : rexp list;
           oflds : (mlstring # rv) list;
           obox : boxitem list;
           obusy : bool;
           olive : bool;
           oface : num |>                       (* its full facet: what `self` is *)
End

Datatype:
  fk = KObj | KMeta | KSlot num | KRev num | KCtl
     | KKern                           (* the kernel's own door: no value ever names it *)
End

Datatype:
  facet = <| fobj : num;
             fkd : fk;
             fall : bool;                       (* every selector of the interface *)
             fallow : mlstring list;            (* otherwise these *)
             ftag : int;
             fepoch : num;
             flive : bool;
             fparent : num option;
             fonce : bool;
             fiface : mlstring;
             fgone : bool |>                    (* revoked: by its revoker, an ancestor's, or the
                                                   death of its object.  Never cleared.  A one-shot
                                                   facet that was used is not live and not gone. *)
End

Datatype:
  pending = Waiting strand rty num              (* expected reply type, label of the ask *)
          | Parked strand rty num rv bool       (* a reply the strand cannot read yet *)
          | AtHole strand mlstring
          | NoArm strand rv                     (* a case on an open type with no arm for this value *)
End

Datatype:
  image = <| ivat : num list;
             iborn : bool;
             ihold : msg list;                      (* messages that overtook Install *)
             icol : num;                            (* highest capture colour consumed *)
             idecls : rexp list;
             iobjs : (num # obj) list;
             ifacets : (num # facet) list;
             irun : strand list;
             ipend : (num # pending) list;
             inext : num;                           (* one allocation counter *)
             isend : (num list # num) list;         (* next stream number to each vat *)
             irecv : (num list # num) list;         (* next stream number expected from each vat *)
             iparts : ((num list # num) # (num # mlstring) list) list;   (* parts of unfinished messages *)
             iwhole : ((num list # num) # mlstring) list;                (* whole, waiting for their turn *)
             ispec : bool;                          (* a branch: world-bound sends are held *)
             iheld : (num list # mlstring) list;    (* destination, frame after the colour *)
             ipoked : bool;
             ilocal : msg list;                     (* sends to objects of this vat, not yet accepted *)
             iout : (num list # mlstring) list;     (* frames of this turn, latest first *)
             iturn : num;                           (* records consumed *)
             ifaults : mlstring list;               (* uncaught exceptions of tells, latest first, at most 8 *)
             ihist : mlstring list;                 (* the records consumed since ibase, latest first: its journal *)
             ibase : mlstring;                      (* the snapshot this history starts from; «» for rinit *)
             irep : bool;                           (* being rebuilt from a history: not yet live *)
             ialias : num list;                     (* the vat this one is a fork of; [] if none *)
             ictl : (num # mlstring) list;          (* rebuild frames waiting for their turn *)
             ictln : num;
             (* a branch (ialias is not []): section 13 of LANGUAGE.md *)
             ipeers : (num list # num list) list;   (* the other vats of the branch: origin, fork *)
             ifloor : num;                          (* inext when it went live: smaller numbers are inherited *)
             iused : (num # num) list;              (* inherited facets (number, epoch) messages came through
                                                       since it went live *)
             iopen : rv list;                       (* reply slots of requests made of it from outside the branch *)
             ispool : (num list # mlstring) list;   (* what the rebuilt history sent to other vats, latest first:
                                                       kept until the branch is joined *)
             ipsend : (num list # num) list;        (* isend and irecv as inherited from the origin *)
             iprecv : (num list # num) list;
             ibroken : bool;                        (* its cut is not consistent with a peer's *)
             iage : num;                            (* slices the open segment has used *)
             iearly : mlstring list;                (* records that came before the rebuild was done *)
             iwant : (num list # num list) list;    (* peers it was told to join that have not yet joined *)
             inotes : (num list # num) list;        (* notices of forks it was not yet told to join *)
             isolo : bool |>                        (* it has enacted or dropped alone: it cannot be joined *)
End
