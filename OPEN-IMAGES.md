# Opening an unfinished resident

The machine should let another vat take control while a resident is still implementing a question. The donor can disappear after transfer. A receiving editor must be able to discover the current question, choose a replacement continuation there, and run it using the receiving vat's present evidence. The history that brought the editor to that point is part of what the image promises to preserve.

## An edit that can see the original run

Run the two commands below from the repository root. The handoff uses two vat processes and SQLite journals. The comparison runs pure transactions against the packaged CakeML worker.

```sh
make handoff
python3 -m calculus.compare_images calculus/examples/compare-images.json
```

The comparison uses two entries of one program. Both entries ask keys 10 and 20, in opposite orders. Both go on to return 7 at the same instruction. The editor sees only the current outcome. Its first action installs a follow-up question at that instruction. Its second action supplies the missing evidence. The edited resident now returns 10 from one archive and 9 from the other. The executable returns action indices `[0, 1]`. With depth 1 the two archives agree for every available edit. Set the view to `receipt` and the different archived clock orders are visible after the first action.

This comparison has a finite observation horizon and a supplied menu of actions. The editor can pick its next action using its prior observations and private state. If any such editor separates two images within the horizon, there is a sequence of actions that exposes different frames. The HOL4 search constructs a shortest one. The Python command uses breadth-first search, reuses an already visited pair of continuations, and calls the native worker for each transition. The native `wrote` result is an observable proposal inside these experiments. [Adaptive editor theorem](hol/imageEditorScript.sml) · [Shortest distinguishing observation](hol/imageEditorSearchScript.sml) · [Application to the worker semantics](hol/openImageEditorScript.sml) · [Exact clock experiment](hol/openImageViewportScript.sml)

## Development record

| Layer | Construction to land | Evidence required |
| --- | --- | --- |
| Source and machine | Represent resident control and reply-dependent branches as data that a receiving vat can load. Reconstruct the residual from the saved origin and prefix. | Both directions between successful load and source reachability, including intermediate points before a return. |
| Editor | Give a reached cut an installable continuation with its own next question. | An editor can distinguish accessible intermediate states even when the surrounding calls have identical completed results. |
| Change of clock | Carry a resident, its ordered prefix and the ability to intervene through successive clock changes. | Identify the hypotheses that allow reflection as well as preservation, and account for newly admitted answers. |
| Native execution | Have the CakeML worker check the encoded image and execute the supported transitions. | A translated operational theorem and a documented wire boundary that includes ill-formed inputs. |
| Trusted vat handoff | Archive an unfinished resident in one vat, load it in a different vat, and operate it after the source disappears. | Exercise continuation replacement, growth, and revocation at the receiving cut using the same native entry point. |

The [transfer calculus](TRANSFER.md) supplies the starting criterion. Two images agree for every editor with a given capability precisely when their spaces of reachable prefixes agree over each exposed frame. The practical question for this phase is which of those spaces can be recovered from portable code and a finite receipt.

Two further obligations matter for the larger language. The native representation must eventually admit a family of reply types indexed by converted request keys, with an adequacy theorem for the warrant and continuation together. The machine must also represent higher equalities of interactions wherever an editor can observe their clock paths. A theorem for a finite word machine can give exact answers about that fragment while leaving these source-language problems open.
