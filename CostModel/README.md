# Operation-count model for Algorithm 1

A Lean model of the cost analysis in §4 of
[*Fast cube roots in F_{p²} via the algebraic torus*](https://ia.cr/2026/392) (Table 2), proved
against the verified algorithm `Fp2Cbrt.algorithm1`.

`Fp2Cbrt.algorithm1` is defined as the value of the counted program (`Fp2Cbrt/PaperAlgorithm.lean`):

    algorithm1Run chain params x := algorithm1G (fieldOps K c params.zeta) (Fintype.card K) chain params.profile x
    algorithm1With chain params x := (algorithm1Run chain params x).val
    algorithm1 params x := algorithm1With (defaultChain (Fintype.card K)) params x

`algorithm1With_eq_direct` proves `algorithm1With chain params x = algorithm1Direct params x` for every
chain whose exponent is the recipe's `h`, where `algorithm1Direct` (`Fp2Cbrt/PaperDirect.lean`) is the
same algorithm written with plain field operations; `algorithm1With_spec` and `algorithm1_spec` follow
from `algorithm1Direct_spec`.

`defaultChain q` selects the fixed Go chain for pp254, pp377, pp381, ip381 and ip575 by
matching the full field size. All other sizes use `powChain (recipeH q)`, including ip765,
where `defaultChain_ip765` proves the fallback is exactly the Go helper. The per-prime cost
theorems below use the default chain. `defaultChain_exponent` proves the required exponent
for every field size. Chain selection uses only natural-number comparisons, which the paper
does not count as field operations.

`powChain h` is `binaryChain h`, or `[.sqr 1]` (which returns `1`) when
`h = 0` (fields of size 4, 7, 19). The part of the model that `algorithm1` needs (counting monad,
chains, recipe, counted and generic programs, bridge, values) is in `Fp2Cbrt/Cost/` (namespace
`CostModel`); the cost theorems and the Go ladder proofs are in `CostModel/`, which imports `Fp2Cbrt`.

## What is proved

`algorithm1Counted params chain x` runs Algorithm 1 with every base-field and extension-field
operation counted in the paper's classes (`M_p`, `S_p`, `C_p`, `A_p`, `M_{p²}`, `S_{p²}`), using the
operation sequences of the Go reference implementation. The addition chain for `w^h` is data
(`Chain`), so its counts `(S_h, M_h)` are computed rather than assumed.

| Theorem | Statement |
|---|---|
| `algorithm1With_spec`, `algorithm1_spec` (`Fp2Cbrt/PaperAlgorithm.lean`) | For every chain computing `w^h` for the recipe's `h`, `algorithm1With chain params` is sound and complete (`RootSpec`); `algorithm1` is the case `defaultChain q`. |
| `algorithm1Run_cost_direct`, `…_cost_adjusted_cube`, `…_weight_le`, `…_weight_direct`, `…_weight_adjusted_cube` (`CostModel/Run.lean`) | The `algorithm1Counted_cost_*` and `_weight_*` theorems below, stated for `(algorithm1Run chain params x).cost` (`algorithm1Run_eq_counted`). |
| `algorithm1Counted_value` | For every chain computing `w^h` for the right `h`, the counted algorithm returns exactly `algorithm1 params x`, for every `x` (axes and zero included). |
| `algorithm1Counted_cost_direct` | q ≡ 4, 7 (mod 9), both coordinates nonzero: cost = ⟨M_h+M_x+L+25, S_h+S_x+L+7, 4, 2L+9, 1, 1⟩, the Table 2 total. |
| `algorithm1Counted_cost_adjusted_cube` | q ≡ 10, 19 (mod 27), both coordinates nonzero, x a cube: the same with one extra M and S (ε = 1) and C = 4 + C_m, C_m ∈ {0, 2, 3}. |
| `algorithm1Counted_weight_le` | On the main path, the weight `#M + 0.8 #S + 3 #M₂ + 2 #S₂` is at most the paper's W = M_h + 0.8 S_h + M_x + 0.8 S_x + 1.8 L + 35.6 + 1.8 ε (non-cubes may stop early). |
| `algorithm1Counted_weight_direct`, `…_adjusted_cube` | In the two cases above the weight equals W. |
| `bls377Chain_exponent/_sqrs/_muls` | The Go chain `ExpByCbrtHelperQMinus7Div9`, translated step by step, computes w^((p−7)/9) with 368 squarings and 75 multiplications (kernel computation). |
| `bls377_cost` | For any field of BLS12-377 size, `algorithm1Run` with the Go chain: cost = ⟨477, 754, 4, 759, 1, 1⟩ and weight = 1085.2, the paper's worked example (p. 14). |
| `lucasGoK_eq_lucasK` | Go's loop form of the ladder (`lucasV2`: start from the top bit, walk bits lb…1, finish with bit 0 = 1) is *equal*, value and counts, to the model's recursive ladder, for every odd e with lb = ⌊log₂ e⌋ − 1. |
| `bls377_lucasGo` | With the exponent limbs and loop bound hard-coded in `fp2/pp377/cbrt.go` (and Go's limb-based bit reads), `lucasV2` is the model's ladder at e = (p+2)/3: 375 M, 376 S, 751 A. The limbs are proved to encode (p+2)/3 (`bls377LucasLimbs_value`). |

Here L = ⌊log₂((q+2)/3)⌋ and (S_x, M_x) = (4,2), (3,2), (6,3), (7,3) for q ≡ 7, 4 (mod 9) and 10, 19 (mod 27).
Every row of Table 2 is a separate lemma in `CostModel/Phases.lean` (`prepareK_cost`, `fusedK_cost`,
`adjustK_cost`, `traceK_cost`, `lucasK_spec`, `recoverK_cost`, `verifyK_cost`); the values of the phases
are in `Fp2Cbrt/Cost/Values.lean`. No discrepancy with the
paper was found.

## All six primes of the Go implementation

The same statements, instantiated for every prime of `fp2-cbrt` (`p` = `q[base10]` in
`fp/<name>/element.go`; chain = the Go helper `ExpByCbrtHelperQMinus<r>Div<d>`; `L` and the ladder
constants from `fp2/<name>/cbrt.go`). Every entry is a theorem; C = 4 + C_m with C_m ∈ {0, 2, 3}
for cubes in the adjusted profiles (C is not weighted, so W is exact there too).

| Prime (Go) | Class | (S_h, M_h) | (S_x, M_x) | L | M | S | C | A | M₂ | S₂ | W |
|---|---|---|---|---|---|---|---|---|---|---|---|
| pp254 (BN254) | q ≡ 19 (mod 27), adjusted | (243, 58) | (7, 3) | 252 | 339 | 510 | 4 + C_m | 513 | 1 | 1 | 752 |
| pp381 (BLS12-381) | q ≡ 10 (mod 27), adjusted | (371, 78) | (6, 3) | 379 | 486 | 764 | 4 + C_m | 767 | 1 | 1 | 1102.2 |
| pp377 (BLS12-377) | q ≡ 7 (mod 9), direct | (368, 75) | (4, 2) | 375 | 477 | 754 | 4 | 759 | 1 | 1 | 1085.2 |
| ip381 (2^372·437 − 1) | q ≡ 4 (mod 9), direct | (369, 37) | (3, 2) | 379 | 443 | 758 | 4 | 767 | 1 | 1 | 1054.4 |
| ip575 (2^567·139 − 1) | q ≡ 4 (mod 9), direct | (559, 37) | (3, 2) | 572 | 636 | 1141 | 4 | 1153 | 1 | 1 | 1553.8 |
| ip765 (2^756·257 − 1) | q ≡ 4 (mod 9), direct | (760, 380) | (3, 2) | 762 | 1169 | 1532 | 4 | 1533 | 1 | 1 | 2399.6 |

The i-p381 row matches the paper's second worked example (p. 14: (369, 37), (3, 2), L = 379,
443 M_p, 758 S_p, 4 C_p, 767 A_p, 1 M_{p²}, 1 S_{p²}, W ≈ 1054) exactly.

New theorems:

| Theorem | Statement |
|---|---|
| `binaryChain_exponent/_sqrs/_muls` (`Fp2Cbrt/Cost/BinaryChain.lean`) | `binaryChain h` is gnark's left-to-right square-and-multiply `Exp` loop as a `Chain`. For every h ≥ 1 it computes `x^h`, with `Nat.log 2 h` squarings and `bitCount h − 1` multiplications. |
| `lucasGoK_limbs_eq_lucasK` (`CostModel/GoLadderLimbs.lean`) | If the limbs encode an odd `e`, `lb + 1 = ⌊log₂ e⌋` and Go's limb bit read agrees with `e.testBit` at positions `0…lb`, then `lucasV2` is the model's ladder at `e`. (`bls377_lucasGo` is the special case, proved separately before.) |
| `<p>Chain_exponent/_sqrs/_muls`, `<p>Chain_exponent_recipe` | The Go helper computes `w^((p−r)/d)` (= the recipe's `h`) with the counts in the table. pp254, pp381, ip381, ip575: translated chains (`Fp2Cbrt/Cost/Chains/`), kernel computation. ip765: `binaryChain` applied to the constant hard-coded in `fp/ip765/element_exp.go` (`ip765GoHelper_eq`: it is `(p−4)/9`), via the general lemmas. |
| `<p>_ladderL`, `<p>LucasLimbs_value`, `<p>_goBit`, `<p>_lucasGo` | `L` as in the table; the Go limbs encode `(p+2)/3`; Go's `lucasV2` with the hard-coded limbs and loop bound is the model's ladder. |
| `<p>_value` | On a field of size p, `algorithm1With` with the Go helper returns `algorithm1`. |
| `ip381_cost`, `ip575_cost`, `ip765_cost` | `algorithm1Run` with the Go helper. Direct profiles: exact cost ⟨M, S, 4, A, 1, 1⟩ and weight W of the table, for any field of that size, any params, any x with both coordinates nonzero. |
| `pp254_cost_cube`, `pp381_cost_cube` | `algorithm1Run` with the Go helper. Adjusted profiles, x a cube with both coordinates nonzero: ∃ C_m ∈ {0, 2, 3}, cost = ⟨M, S, 4 + C_m, A, 1, 1⟩ and weight = W. |
| `pp254_weight_le`, `pp381_weight_le` | `algorithm1Run` with the Go helper. Every main-path input (cube or not, any params): weight ≤ W. |
| `ip381P_eq`, `ip575P_eq`, `ip765P_eq` | The Go primes are 2^372·437 − 1, 2^567·139 − 1, 2^756·257 − 1. |

The files in `Fp2Cbrt/Cost/Chains/` are generated by `scripts/translate_chain.py <element_exp.go> <Func>
<LeanName> <out> <r> <d>` (which also checks in Python that the exponent is (q − r)/d); the files in
`CostModel/Primes/` by `scripts/gen_prime.py <fp2-cbrt root> <go name> <LeanName> <out>` (run from the
repository root). The numbers the generator writes are all re-proved in Lean, so a wrong one fails the build.

## Modelling choices

- Constants that depend only on the field (−16c, (−c)⁻¹, ζ², ζ³, ζ⁶) are precomputed; each multiplication
  by one is one `C_p` (two for an extension element). Negations and comparisons are free, as in the paper.
- The ladder mirrors `Fp2Cbrt.lucasPair` (recursive halving). `CostModel/GoLadder.lean` proves it equal to the
  Go loop `lucasV2`, so the ladder row of Table 2 also holds for the Go code's ladder as written.
- The axes are counted too, but Table 2, and these theorems, cover only the main path.
- The statements are about any finite field of the given size; the BLS12-377 corollary does not prove p prime.
- A cost theorem is about this model of the algorithm. It does not measure the Go code.

## Every operation is counted, by typing

`Fp2Cbrt/Cost/Generic.lean` writes Algorithm 1 once, `algorithm1G ops q chain profile x`, over abstract
types `R` (base field) and `X` (extension) with no type-class instance on them, in an abstract monad `M`
(only `[Monad M]`). The only functions that take or produce `R`/`X` values are the fields of the
interface `ops : Ops M R X`: counted `mul`, `sqr`,
`add`, `sub`, `dbl`, `cmul` (by a *named* constant from `Const`: c, −16c, (−c)⁻¹, ζ, ζ², ζ³, ζ⁶),
`mulE`, `sqrE`; free `eq`, `eqE`, `neg`, `mk`, `re`, `im` and the literals `zero`, `one`, `two`.
So `x * y`, `x + y`, `2`, `x = y` as a decision cannot be written in the generic code, and because `M` is
abstract a counted operation's result cannot be taken out without binding it (no `.val`), so its cost
cannot be dropped. Lean rejects all of these (`checks/GenericSig.lean` shows the signature of
`algorithm1G` and the rejected terms). The model is the instance `M := Counted`.

`Fp2Cbrt/Cost/Bridge.lean` instantiates the interface with the real field (`fieldOps K c ζ`: the
counted primitives, `Const` read as the actual constants) and proves the bridge

    algorithm1Counted params chain x = algorithm1G (fieldOps K c params.zeta) (Fintype.card K) chain params.profile x   -- M := Counted

as `Counted` values (same value, same cost; the ladder by strong induction), for every parameter set,
chain and input. In the direct profiles any `ζ` gives the same run (`algorithm1G_direct_zeta_irrel`).
`algorithm1Run` is this program, so `algorithm1` is computed by it. In `CostModel/GenericBridge.lean`
the headline theorems are also restated for the generic program: `algorithm1G_value`,
`algorithm1G_cost_direct`, `algorithm1G_cost_adjusted_cube`, `algorithm1G_weight_le`, `bls377G_cost`.

Limits: the guarantee is about the Lean model. That `fieldOps` sends each interface field to the
right counter (`mul` to `mulK`, `sqr` to `sqrK`, …) is checked by reading its 17 lines; the types do not
rule out, say, `mul := sqrK`. Whether `algorithm1G` is a faithful transcription of the
Go code is still checked by reading (except the ladder, `GoLadder.lean`); one interface call counts as
one paper operation whatever Go's field arithmetic costs; negations, comparisons, `mk`/`re`/`im` and
literals are free by the paper's convention; control flow on `eq` and on ℕ data is unrestricted. The
interface has a literal `one` beyond the spec's list: the chain runner reads out-of-range registers as 1,
as `Chain.runK` does.

## Build

From the repository root:

```sh
lake build CostModel                    # also part of the default `lake build`; warnings are errors
lake env lean checks/CostModelAxioms.lean
lake env lean checks/GenericSig.lean
```

`#print axioms`: `propext`, `Classical.choice`, `Quot.sound` for the main theorems; the chain facts need at most
`propext`. No `sorry` or `native_decide`. The chain file is generated by `scripts/translate_chain.py`.
