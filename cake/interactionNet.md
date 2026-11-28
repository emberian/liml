# Checked routing for live graphs

Give a graph the CakeML delivery checker when you construct or resume it. The first run links the shipped assembly with the same small C runtime as the other workers. Further runs use a content-addressed executable. Supported targets are Linux and macOS on arm64 and x86-64.

```python
from cake.interactionNetBackend import CheckedRouting
from runtime.interaction_net import InteractionNet

with CheckedRouting() as admission:
    graph = InteractionNet(lambda r: r.provider == "feed", admission=admission)
    graph.source("feed", "text")
    graph.node("window", "view")
    graph.connect("feed", "window")
    graph.publish("feed", "first frame")
    assert graph.advance() == [{"view": "window", "value": "first frame"}]
```

The graph owns the current binding, grant, cursor, signal value and event mode. It short-circuits the host grant lookup for obsolete routes. Each envelope passes through the native worker with both complete routes, a boolean grant, both cursor readings, and a bit requesting reaction. The bit is true for a fresh event occurrence or a changed state signal. For each call the adapter assigns distinct natural numbers to the string identifiers it sees. Fork origin, provider, receiver, slot and epoch all participate in comparison. Sibling forks that require distinct future bindings need distinct origin names. Use `InteractionNet.resume(image, destination_grant, admission=admission)` to keep checked routing after restoring a capture.

A decision of zero discards the envelope. One advances the watermark. Two advances the watermark and calls the host reaction. A repeated state signal with a higher cursor takes the second path. Two identical occurrences at distinct fresh cursors both take the third path. The null signal can clear a visible value. The host owns payload validation, grant effects, rendering, snapshot parsing, and callbacks. A callback can rebind other slots or enqueue work for a future turn.

`hol/interactionNetScript.sml` proves that after replacing a binding, every later sequence of slot edits and routed deliveries leaves envelopes from that previous epoch ineligible. `iroute_one_by_plan` connects the three decisions to the full callback interface. For a callback that itself rewires the network, `obsolete_after_reactive_prefix` carries the rejection through an arbitrary partially consumed turn. Its premise is that callback edits preserve or increase every slot epoch, as every kernel binding edit does. The other-fork theorem excludes an envelope with a mismatched origin. Disjoint slot updates commute in the slot table, which independently records the accepted cursor and value at each key. The stronger FIFO turn model preserves callback output order and composes over chunks. A turn-boundary image carries the next queue, and grants can change when execution resumes. These scheduling results assume total handlers for the steps being modeled. The host's retry-on-exception behavior is a further execution policy.

`cake/interactionNetExecutionScript.sml` proves that valid packets implement the routing decision and gives an unconditional CakeML application theorem for every word list. `interactionNetExport.sml` compares the serialized declaration AST with `interactionNet.sexp`. The persistent native worker uses a version handshake. `CheckedRouting` owns its process and can be shared by several graphs until its context closes.

Run the native integration cases, including a restored two-hop view and repeated event occurrences, from the project root.

```sh
python3 -m unittest cake.interactionNetChecks
```

To rebuild the proof and verify both shipped targets with the project’s HOL4, CakeML and v3400 compiler environments, use:

```sh
"$HOLDIR/bin/Holmake" -C hol -j1 interactionNetTheory.uo
"$HOLDIR/bin/Holmake" -C cake -j1 interactionNetExecutionTheory.uo
"$HOLDIR/bin/hol" --holstate="$CAKEMLDIR/misc/cakeml-heap" < cake/interactionNetExport.sml
cake/interactionNetWorker --check
```

For an intentional semantics change, set `INET_REGENERATE=1` on the export command, then run `cake/interactionNetWorker --regenerate` and the checks above. `--build` prints the executable path. An explicit worker executable can be passed to `CheckedRouting(executable)` for integration tests.
