# What survives when two captures meet

Suppose one vat keeps a region's access key, a reply witness and a camera state. Another keeps the same key, a reply witness and a position estimate. Each can omit an unrelated field. If the witness type reads the key, retaining that witness also retains the key. A **closed mask** expresses this condition for every retained declaration, including dependencies inside its type annotation. [Scope closure](../attic/cubical/GenerativeSupportClosure.agda)

## Written programs

Two independently captured programs may assign different de Bruijn indices to the same variable. Expand both into the original declaration order and compare their written source. Giving both captures and a path between the expansions is equivalent to giving one program on their intersection. The result holds for families and for a request's four operands, including both computations under the future reply binder. The receiver on the intersection reports the same first failed obligation as either branch and can accept a receipt from either one. The comparison uses full annotated code, so a discarded argument can still affect admission. [`Fork.program` and `Fork.family`](../attic/cubical/GenerativeSupportOverlap.agda) · [`Fork.common` and `At.Rejoin`](../attic/cubical/GenerativeRequestOverlap.agda)

## Live worlds

Let `x` and `y` be the actual worlds captured by the two vats. Their key values, grant objects and run histories can differ. Project each onto the shared declarations. The type of ways to regraft these captures is

```text
(union world, paths back to x and y)  ≃  (left x ≡ right y).
```

The right side includes the motion of the values and the motion of their dependent warrants. Supplying one such path constructs the union world. Distinct paths can matter even when they have identical endpoints. An empty shared path space rules out a regraft. The construction works with empty types in fields that both vats omitted. Recovering the *full parent* additionally requires values for those fields and warrants for those specific values. [`Branches.residual` and `regraft`](../attic/cubical/GenerativeUnpinnedCapture.agda) · [`Arrivals.parents` and `fixed`](../attic/cubical/GenerativeFullParentCapture.agda)

## A suspended reply

A single well-formed four-declaration scope shows how much information a merge can carry. It declares a shared key, a western key, an eastern key and a funded reply to the shared key. Each vat omits the other vat's private key. Give all raw coordinates the unit type and let `X` be the warrant type. For every `x, y : X`, the proof constructs two actual captures whose space of regrafts is equivalent to `x ≡ y`. Choosing the circle for `X` gives integer-many ways to merge the same pair at its basepoint. A uniform procedure returning either a merge witness or a refutation for every pair on this one signature would decide circle equality and contradict its loop space. [`Family.represents`](../attic/cubical/GenerativeRegraftUniversality.agda) · [`Circle.windings` and `no-decider`](../attic/cubical/GenerativeRegraftDecision.agda)

The executable description in Cubical Agda walks the shared declarations in their original order. At a shared reply declaration, a vat can park after choosing how the previous context moves and how the newest raw ticket moves. Its outstanding question asks for a path between the two ticket warrants along both chosen motions. The resident protocol accepts that evidence as its answer, resumes with the merged world and returns proof that it kept the parked choices. The equivalence `plays` accounts for every way to resume at this cut. [`At.inspect` and `Newest.Arrivals.Resident`](../attic/cubical/GenerativeCaptureReply.agda) · [`At.await`, `plays` and `returns`](../attic/cubical/GenerativeItineraryHole.agda)

## Moving the two runs

If the western branch follows a path `p` and the eastern branch follows `q`, their old comparison `c` becomes `inverse(left(p)) · c · right(q)`. The union can keep its stored world and append the branch motions to its record of arrival. Carrying that record twice agrees with carrying it through the composite. The request's continuation may read the record. At any stage of key conversion, the dispatched grant, the remote reply sequence, the terminal cut and the returned value follow their respective dependent types. [`Move.compared` and `composed`](../attic/cubical/GenerativeRegraftClocks.agda) · [`Issue.Change.Response`](../attic/cubical/GenerativeRegraftDispatch.agda)

The native frame protocol currently checks finite grants at supplied coordinates. General higher paths and the dependent regraft operation above execute in the Cubical model. A native implementation for a particular family needs a representation and a checker for its path witnesses. [Native frame format](GENERATIVE-FRAMES.md)

## What a continuation can observe

Fix the western warrant `x`. Consider a continuation accepting every eastern arrival `y` and its actual paid merge `m`, with output in `R(y)`. For the four-declaration scope above, the type of these continuations is equivalent to `R(x)`. Its seed is the value on the identity merge. For every other merge, its return value is transport of that seed along the route classified by `m`. In particular every observer whose result type is constant in `y` takes the same value on every such arrival. [`Results.classify`, `action` and `constant`](../attic/cubical/GenerativeRegraftObservation.agda)

For circle warrants, choose the integer cover of the circle as the result family. One positive turn moves the seed `0` to `1`. A resident asks the peer for the missing route, regrafts the actual branch worlds, and returns the resulting coordinate. On returning to the basepoint it can produce every integer. Combining two routes adds their readouts. A plain integer-valued continuation defined on *all* eastern arrivals cannot reproduce even the basepoint readouts `0` and `−1`. [`Dial.resume`, `shows`, `compose` and `no-flat-extension`](../attic/cubical/GenerativeRegraftHelix.agda)

At that fixed pair the existing signed-integer wire format completely represents a paid regraft. Any saved receipt reopens to the same merge up to a path, and any accepted response equals its canonical re-encoding. For an arbitrary list of route segments, sending their winding coordinates to circle-worker operation `[41,1,0]` produces precisely the bytes for regrafting their composite. For example, `+4, −7, +2` returns `[1,1,0]`, the encoding of `−1`. The CakeML worker computes the integer response. Reconstructing the higher union from those bytes and relating it to the original captures takes place in Cubical Agda. [`reopens`, `canonical` and `Itinerary.installed`](../attic/cubical/GenerativeRegraftWire.agda) · [CakeML entry theorem](../cake/circleTransportExecutionScript.sml)
