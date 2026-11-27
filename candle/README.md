# Carry fibers in Candle

Run `python3 candle/check.py` from the repository root on x86-64 Linux with an installed Candle checkout at `~/dev/candle`. Set `CANDLE_ROOT` or pass `--candle-root PATH` for another checkout. To retain the kernel output, add `--save-event carry.event`. The checker starts a fresh process, loads the pinned HOL Light prelude through `theorems.ml`, and submits `Carry.ml` on stdin. An optional command after `--` can start the same process on a remote Linux host.

```sh
python3 candle/check.py -- ssh proof-host 'cd ~/dev/candle/candle/build && exec stdbuf -oL ./cake --candle'
```

## What the six claims establish

A restriction takes a newer address to the older one from which it descends. `VAT_CARRY_COMPOSE` identifies the fiber of a composite with the existence of a compatible intermediate address. `VAT_PARTIAL_CARRY_FACTOR` proves that intermediate unique for a successful two-edge carry when the newer edge relation is single-valued. The relations may be undefined on some inputs. The HOL4 theory `carryAlgebra` expresses partial maps with options and supplies the forward and inverse maps of a bijection with staged witnesses.

The remaining four claims concern the two routes `Idle, Idle, Grow` and `Swap, Swap, Grow` in chronological order. Three Boolean projections encode the HOL4 addresses `Old Lhs`, `Old Rhs` and `Arrival`. The address-table theorem checks closure and the restriction table on these three projections. The ambient function type contains other functions. Both composite restrictions agree on every terminal selector. Starting from the same saved left port and ending at Arrival, the first post-departure address is left on the idle route and right on the swap route. An explicit negated equality proves the distinction. The checker also submits the contrary equality to `REFL_TAC` and requires its actual failure.

The Candle script is an independent HOL Light formulation. It transfers no HOL4 proof objects. HOL4 separately covers arbitrary histories, receipt validation, restore and the executable CakeML program. The Candle claims cover the carry law and the three-step counterexample.

## Replay record

The 2026-11-27 run used [Candle source at bc9fdcf897ff93d921d095f10f11048be35ef493](https://github.com/CakeML/candle/tree/bc9fdcf897ff93d921d095f10f11048be35ef493) with its prescribed [CakeML x64 release 3286](https://cakeml.org/regression/artefacts/3286/cake-x64-64.tar.gz). The archive SHA-256 was `4e074090eb04d8fdfb62536457adb31c98e1b17f6cd66c9483806601251053b7`. Both builds used the existing Candle REPL protocol. The local Docker run linked the release assembly and basis FFI using the repository's two patches and the release Makefile's Linux flags. Its binary SHA-256 was `d361be3839f31811328d5a0da1ecea15a8a73f369c77e34a288355f16bb930d3`. A second run used the existing persvati binary, SHA-256 `252490b6064b9a2eaf51ec4f96dabea93aeeb4ea7d0b3d367b7086bd18958d1f`.

Both produced identical bytes from `Kernel.print_thm` for the conjunction of all six theorems. The sequent has empty hypotheses. Its context contains twenty constant specifications, equality, and the primitive types `bool` and `fun`, with zero `NewAxiom` updates. The checker compares the exact event text from its header through the final context entry against SHA-256 `223ae0fe272c721654a33fd13a7e5952a2e8686991aeb0e0b19c657d6ca5431f`. The optional `--log FILE` captures the complete REPL transcript.
