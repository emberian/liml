# Moving a live vat

From the project root, `python3 cluster/host.py` runs a coordinator on stdin/stdout. Its two local members are `west` and `east`. Each owns a separate process and heap for each vat it hosts. `VAT_KERNEL` selects the same ML executable as the standalone runtime. After building the kernel, run `python3 -B cluster/test_cluster.py` for the two-member handoff and concurrent resumption test.

Send one JSON object per line. Replies have `ok` and either `value` or `error`. Start a suspended image on `west`.

```json
{"op":"spawn","member":"west","code":["tip","home","flip","tip","if-arrival"],"slot":"lhs"}
```

Substitute the returned `vat:…` string for `REF` below. The `send` operation forwards an ordinary [vat runtime](../runtime/vat.py) turn. The receipt issued on `west` works on `east`.

```json
{"op":"send","vat":"REF","turn":{"op":"step","event":"grow"}}
{"op":"send","vat":"REF","turn":{"op":"issue","target":"arrival"}}
{"op":"move","vat":"REF","member":"east","if_generation":0}
{"op":"send","vat":"REF","turn":{"op":"resume","receipt":[2,9,2]}}
{"op":"where","vat":"REF"}
```

The program returns the opposite departure port when the tip is `arrival`. The last two replies return `old-rhs` and `{"member":"east","generation":1}`. `fork` takes the same `vat` and `member` fields as `move` and returns a new reference at generation zero. Forking a pending vat gives each branch an independent opportunity to settle. Moving it preserves the single opportunity. Supplying `if_generation` on a request rejects a stale observation of ownership before the worker receives the turn.

For configured members, pass a JSON file to `python3 cluster/host.py members.json`. Each `argv` must launch a fresh worker speaking the vat protocol over stdin/stdout. An optional `cwd` sets the launcher's working directory. For example, a fixed deployment with the runtime and kernel installed at each site can use these member entries.

```json
{
  "west": {"argv": ["python3", "/opt/vat/runtime/vat.py"]},
  "east": {"argv": ["ssh", "-T", "east.example", "python3", "/opt/vat/runtime/vat.py"]}
}
```

Run `VAT_TEST_MEMBERS=members.json python3 -B cluster/test_cluster.py` to exercise the same handoff, fork and admission tests on configured `west` and `east` workers.

To put just `east` in a local Linux container, set `VAT_TEST_DOCKER_IMAGE` to an installed image containing Python 3.10+ and `cc`. For example, run `VAT_TEST_DOCKER_IMAGE=ghcr.io/astral-sh/uv:python3.12-bookworm python3 -B cluster/test_cluster.py`. Each worker gets its own temporary build directory. The test disables network access and image pulls, and mounts the runtime and generated kernel files read-only.

The coordinator serializes calls to each reference, including snapshots and migrations. Threads using `Cluster.turn` can run independent vats concurrently. The JSON-lines CLI serves one request at a time. The source remains authoritative until the destination validates its image and acknowledges installation. The coordinator then swaps the route, increments its generation and closes the old worker. Only the coordinator holds the worker pipes. Member disks can be independent because only the image bytes travel through the coordinator.

This prototype keeps routes and active images in memory. References last for the coordinator session. A failed destination install leaves the existing route usable. A lost reply from an active worker makes that vat unavailable with an unknown turn outcome. The coordinator never automatically replays that turn. A stalled worker can block its vat. The trust model assumes a single coordinator and cooperative members.
