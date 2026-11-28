# The worker that owns a live graph's routing state

Every `InteractionNet` starts one `liveStateWorker` process and stops it when the graph is closed or collected. The worker holds each input slot's binding epoch, provider, origin, cursor and stored payload, and the grant law. The Python graph holds none of these. It reads them from the worker and asks the worker to decide every delivery. The worker is a vat (`deep/hol/wstate`): the first run links the shipped assembly with its four-call transport `deep/wstate/ws_ffi.c`. Started with a journal path (`LiveState(journal=...)`), it records each request before answering and a later process on the same file rebuilds its state by replay. Further runs use a content-addressed executable. Supported targets are Linux and macOS on arm64 and x86-64.

```python
from runtime.interaction_net import InteractionNet

with InteractionNet(lambda route: True) as graph:
    graph.source("feed", "text")
    graph.node("window", "view")
    route = graph.connect("feed", "window")
    graph.publish("feed", "first frame")
    assert graph.advance() == [{"view": "window", "value": "first frame"}]
    graph.revoke("feed")
    graph.publish("feed", "second frame")
    assert graph.advance() == [] and graph.reading("window") == (1, "first frame")
```

## Requests

A request is one line of decimal naturals, each followed by one space. The reply has the same form. The worker runs `ws_step` from `hol/liveStateScript.sml` on the request and its current state. A line it cannot read, or a request of the wrong shape, is answered with `2` and leaves the state alone. `cake/liveStateBackend.py` has one method per request and keeps nothing between calls.

| First word | Method | Effect |
| --- | --- | --- |
| 0 | handshake | Replies `41 1`. |
| 1 | `bind` | Rebinds a slot to a provider or to nothing, clears its cursor and payload, records the origin and adds one to its epoch. |
| 2 | `mail` | Offers an envelope. The worker accepts it when the host bit is set, the provider's grant is active, the route names the slot's current provider, epoch and origin, and the cursor is newer. Reply 0 discards it, 1 advances the cursor, 2 also reports a changed or event payload. |
| 12 | `plan` | What `mail` would answer now. Changes nothing. |
| 3 | `read` | The slot's epoch, origin, provider, cursor and payload. |
| 4 | saved cell | An item of an image. Only a slot that was never bound or restored accepts one. |
| 5, 6 | `law`, `law_read` | Grants or revokes a provider name, or reads its grant. Every name is granted until its first edit. |
| 7, 8 | `regraft`, `object_read` | A guarded write under a captured grant token, and a read of its target. |
| 9, 10, 11 | `claim`, `delegate`, `advance`, `owner_read` | Custody of an endpoint under an epoch that each accepted turn spends. |
| 13, 14 | `dump`, `load` | The whole state as saved items, and their installation. Each item is accepted only where nothing has happened yet; `load` replies with the number refused. |

The graph uses requests 1 to 3, 5, 6, 12, 13 and 14. It sends `plan` before a viewport or resident machine consumes an envelope, or a demand gate re-evaluates interest, and sends `mail` after that step succeeds. A step that raises leaves the envelope queued and the worker unchanged.

## What the graph still does

Port, slot and origin names are strings in Python and numbers on the wire. Each graph numbers them in order of first use and never reuses a number. `"local"` is 0, the origin of a slot that was never bound. A payload is sent as the UTF-8 bytes of its compact JSON, one word per byte, and the worker compares payloads as word lists.

The graph keeps the subscriber table and the FIFO queue, which choose the envelopes to attempt and their order. It calls the host's `permit(route)` and sends the answer as the host bit. It runs the node functions on what the worker returns. `snapshot()` stores the worker's answer to request 13 in image version 6. `resume()` starts a fresh worker and sends that answer back as request 14, so bindings, cursors, payloads, the grant law, guarded targets and custody heads are those of the saved worker. `worker/TRUST-PYTHON.md` lists what is trusted of this Python.

## Checks

`hol/liveStateScript.sml` states what the shipped program's step function guarantees over any sequence of requests. After a slot is rebound, no later envelope addressed to an earlier epoch is accepted (`wire_replaced_route_never_reappears`). A revoked provider is not heard until its name is granted again (`wire_revoked_provider_stays_silent`). `plan` agrees with `mail` (`ws_plan_agrees`).

```sh
python3 -m unittest cake.liveStateChecks
python3 tests/always_accept.py
```

The first runs the worker's decisions on the wire and through a graph. The second runs two demos on the shipped worker and on `wsvatLax`, a test-only build of the same program that accepts every check, and fails if a demo's output is the same on both.

The assembly archives `cake/generated/wsvat-{arm8,x64}.S.gz` are produced by CakeML's in-logic compiler from the proof build in `deep/hol/wstatec`. `cake/liveStateWorker --build` links the archive and prints the executable path. `--regenerate` and `--check` do not apply to this program. Set `LIVE_STATE_WORKER` to run a graph on another executable.
