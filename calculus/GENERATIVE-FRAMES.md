# Compiling a dependent request frame

A frame computes a request key and a warrant for that key. When a reply arrives, its destination and callback run in the original environment extended by the reply. The JSON source format accepts raw, scoped expressions for all four fields. The Agda decoder checks the declarations, checks each operand's dependent type, and normalizes the accepted program to four variable selectors. The native worker checks the supplied grant facts again at issue and delivery.

From the repository root, with Agda and cubical-0.9 available, run the example below. `AGDA` can name the compiler executable and `CUBICAL_DIR` can point at the directory containing `cubical.agda-lib`. Each command writes its successful result to a file suitable for sending to the next vat.

```sh
python3 -m calculus.generative_frame compile calculus/examples/generative-source.json -o image.json
python3 -m calculus.generative_frame issue image.json \
  --fact 0 10 4 --fact 0 20 6 --fact 1 10 5 -o offer.json
python3 -m calculus.generative_frame deliver offer.json --reply 9 \
  --fact 0 10 4 --fact 0 20 6 --fact 1 10 5 --fact 1 10 9 --fact 0 10 8
```

The source declares keys 10 and 20 followed by their respective tickets 4 and 6. Its key expression projects the first component of a dependent pair. Its permit expression applies a constant function to a ticket that must belong to key 10. The clock exchanges the two ports, moving permit 4 to 5. The independently supplied reply 9 moves back to 8. The callback selects the arriving reply. Delivery returns `[3,10,10,9,8,8,3]`, including the original reply, its transported value, the callback output and the clock code. Omitting the current grant `0 10 8` returns `[2]`. [Authored JSON frame](examples/generative-source.json)

To see why a discarded argument matters, change the last `["slot", 1]` in `frame.permit` to `["slot", 0]`. The function still returns the original permit. Its argument now belongs to key 20. Compilation rejects the frame before an offer can be issued.

## Source format

| Field | Meaning |
| --- | --- |
| `spine` | Slot arities in declaration order, oldest first. The native ground fragment supports `"key"` and `"ticket"` here. |
| `declarations` | The raw wire declarations, **newest first**. Each declaration is interpreted in its own older prefix. |
| `frame` | An object with `key`, `permit`, `destination`, and `callback` expressions. Slot 0 names the newest binding. The last two expressions have the incoming reply at slot 0. |
| `values` | One natural per spine entry, **oldest first**. The declaration on a ticket identifies its owning key. |
| `home`, `clock` | The initial Boolean port and a list of Boolean clock steps in traversal order. |

The arity atoms are `"key"` and `"ticket"`. Compound arities are `["arrow", a, b]` and `["product", a, b]`. Forms are `"name"`, `["reply", k]`, `["pi", A, B]`, and `["sigma", A, B]`. The second form of a product or sum can refer to its bound input.

| Expression | Operands |
| --- | --- |
| `["slot", n]` | De Bruijn index counted from zero. |
| `["lam", A, body]` | Argument form and body under the binder. |
| `["app", a, f, x]` | Argument arity, function and argument. |
| `["pair", B, x, y]` | Second component's form under the first binder, then both component expressions in the original scope. |
| `["first", b, p]`, `["second", a, p]` | Arity of the omitted component and the pair. |
| `["as", t, A]` | Expression and its claimed form. |

The JSON adapter supplies constructor syntax to a closed safe Agda module. The same kernel that checks the metatheory decides whether the image opens and computes the output words. At the native stage the grant facts are explicit trusted-cut inputs. The finite worker represents key identifiers, tickets and a two-port clock; richer semantic worlds stay in the metatheory. [Wire decoder](../cubical/GenerativeWireImage.agda) · [Selector extraction](../cubical/GenerativeNativeImage.agda)
