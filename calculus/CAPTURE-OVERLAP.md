# What survives when two captures meet

Suppose one vat keeps a region's access key, a reply witness and a camera state. Another keeps the same key, a reply witness and a position estimate. Each can omit an unrelated field. If the witness type reads the key, retaining that witness also retains the key. A **closed mask** expresses this condition for every retained declaration, including dependencies inside its type annotation. [Scope closure](../cubical/GenerativeSupportClosure.agda)

## Written programs

Two independently captured programs may assign different de Bruijn indices to the same variable. Expand both into the original declaration order and compare their written source. Giving both captures and a path between the expansions is equivalent to giving one program on their intersection. The result holds for families and for a request's four operands, including both computations under the future reply binder. The receiver on the intersection reports the same first failed obligation as either branch and can accept a receipt from either one. The comparison uses full annotated code, so a discarded argument can still affect admission. [`Fork.program` and `Fork.family`](../cubical/GenerativeSupportOverlap.agda) · [`Fork.common` and `At.Rejoin`](../cubical/GenerativeRequestOverlap.agda)

## Live worlds

Let `x` and `y` be the actual worlds captured by the two vats. Their key values, grant objects and run histories can differ. Project each onto the shared declarations. The type of ways to regraft these captures is

```text
(union world, paths back to x and y)  ≃  (left x ≡ right y).
```

The right side includes the motion of the values and the motion of their dependent warrants. Supplying one such path constructs the union world. Distinct paths can matter even when they have identical endpoints. An empty shared path space rules out a regraft. The construction works with empty types in fields that both vats omitted. Recovering the *full parent* additionally requires values for those fields and warrants for those specific values. [`Branches.residual` and `regraft`](../cubical/GenerativeUnpinnedCapture.agda) · [`Arrivals.parents` and `fixed`](../cubical/GenerativeFullParentCapture.agda)

## A suspended reply

The executable description in Cubical Agda walks the shared declarations in their original order. At a shared reply declaration, a vat can park after choosing how the previous context moves and how the newest raw ticket moves. Its outstanding question asks for a path between the two ticket warrants along both chosen motions. The resident protocol accepts that evidence as its answer, resumes with the merged world and returns proof that it kept the parked choices. The equivalence `plays` accounts for every way to resume at this cut. [`At.inspect` and `Newest.Arrivals.Resident`](../cubical/GenerativeCaptureReply.agda) · [`At.await`, `plays` and `returns`](../cubical/GenerativeItineraryHole.agda)

## Moving the two runs

If the western branch follows a path `p` and the eastern branch follows `q`, their old comparison `c` becomes `inverse(left(p)) · c · right(q)`. The union can keep its stored world and append the branch motions to its record of arrival. Carrying that record twice agrees with carrying it through the composite. The request's continuation may read the record. At any stage of key conversion, the dispatched grant, the remote reply sequence, the terminal cut and the returned value follow their respective dependent types. [`Move.compared` and `composed`](../cubical/GenerativeRegraftClocks.agda) · [`Issue.Change.Response`](../cubical/GenerativeRegraftDispatch.agda)

The native frame protocol currently checks finite grants at supplied coordinates. General higher paths and the dependent regraft operation above execute in the Cubical model. A native implementation for a particular family needs a representation and a checker for its path witnesses. [Native frame format](GENERATIVE-FRAMES.md)
