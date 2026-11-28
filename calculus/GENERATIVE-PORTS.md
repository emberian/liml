# Reopening a request in a larger port chart

A saved request can keep its key and destination while its reply family gains addresses. Write an injection from the old addresses into the grown addresses and give the old and grown clocks as forward permutation tables. The worker checks that the grown clock, restricted to the embedded old addresses, agrees with the old clock. The source image supplies the four closed operands and the lexical tickets. It uses the neutral binary chart (`home: false` and `clock: []`) so the written descriptor supplies the physical route unambiguously.

A ticket with payload `q` at address `a` is the number `q * width + a`. The issue operation rebases the old lexical tickets and captured callbacks using the injection. A delivery supplies an independent ticket in the grown chart. The worker checks the current grants, applies the inverse grown clock to the arrival, and runs the callback with that returned ticket. `old_ticket` gives the returned ticket in original coordinates when its address comes from the old chart. A JSON `null` means the callback received a genuinely new address. An old callback can still return a captured lexical ticket in either case.

## One reply hides a swap and another detects it

Compile the checked higher-order capture. Its lexical key is 10 and its warrant is 4. With old width 4 that ticket has payload 1 at address 0. After growing the chart to five addresses, the same ticket is 5.

```sh
python3 -m calculus.generative_frame compile calculus/examples/generative-capture.json -o image.json

python3 -m calculus.generative_ports issue image.json --home 0 --injection 0 1 2 3 \
  --old-clock 0 1 2 3 --grown-clock 0 1 2 3 4 --grant 0 10 5 -o idle.json
python3 -m calculus.generative_ports issue image.json --home 0 --injection 0 1 2 3 \
  --old-clock 0 2 1 3 --grown-clock 0 2 1 3 4 --grant 0 10 5 -o swap.json

for offer in idle.json swap.json; do
  python3 -m calculus.generative_ports deliver "$offer" 4 --grant 0 10 5 --grant 0 10 4
  python3 -m calculus.generative_ports deliver "$offer" 1 --grant 0 10 5 --grant 0 10 1 --grant 0 10 2
done
```

Both offers expose the same remote port 0, request key 10 and sent warrant 5. Their archived clocks differ. The same reply at the new address 4 returns 4 in either run. The same reply at the surviving address 1 distinguishes the runs.

| Clock | Arrival | Home return | Callback result | Old ticket |
| --- | ---: | ---: | ---: | ---: |
| Identity | 4 | 4 | 4 | `null` |
| Swap 1 and 2 | 4 | 4 | 4 | `null` |
| Identity | 1 | 1 | 1 | 1 |
| Swap 1 and 2 | 1 | 2 | 2 | 2 |

Remove `--grant 0 10 2` from the delivery of 1. The identity still succeeds. The swapped callback requires the home grant for ticket 2 and returns `[2]`. The full portable offer retains the original source image, both clocks, and the injection, so a new process can check it against the table at delivery. A malformed permutation, incompatible restriction, or inconsistent issued stamp returns `[0]`. [Finite clocks and ticket embeddings](../hol/generativePortGrowthScript.sml) · [Compilation of the four operands and exact grant condition](../hol/generativePortGrowthFrameScript.sml)

## Opposite directions of a three-cycle

A swap equals its own inverse. A three-cycle exposes the direction used on return. Embed the four old addresses as `[2,0,3,1]`. The old cycle sends 0 to 1 to 2 to 0. Its extension sends grown address 2 to 0 to 3 to 2.

```sh
python3 -m calculus.generative_ports issue image.json --home 0 --injection 2 0 3 1 \
  --old-clock 1 2 0 3 --grown-clock 3 1 0 2 4 --grant 2 10 7 --grant 0 10 5 -o cycle.json
python3 -m calculus.generative_ports deliver cycle.json 7 --grant 2 10 7 --grant 0 10 5 \
  --grant 0 10 7 --grant 2 10 8
```

The old warrant 4 embeds as 7 at home port 2 and travels forward as 5 to port 0. An independent reply 7 at port 0 carries payload 1 and grown address 2. The inverse cycle returns it with address 3, so the callback obtains ticket 8 and its old-coordinate ticket is 6. Replacing the home grant for 8 with a grant for 5 refuses delivery.
