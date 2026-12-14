module

public import Fp2Cbrt.Cost.Bridge
public import Fp2Cbrt.Cost.DefaultChain
public import Fp2Cbrt.Cost.Values

/-!
# Algorithm 1

`algorithm1` is defined as the value of the counted program `algorithm1Run`: the generic
Algorithm 1 `algorithm1G` (`Fp2Cbrt/Cost/Generic.lean`) run on the real field with every
operation counted (`fieldOps`), with an addition chain for `w ^ h` as data. The operation counts
of `algorithm1Run` are proved in `CostModel/`. `algorithm1With_eq_direct` proves the value equal to
`algorithm1Direct` (`Fp2Cbrt/PaperDirect.lean`, the same algorithm with plain field operations)
for every chain computing `w ^ h`, and `algorithm1_spec` follows from `algorithm1Direct_spec`.
-/

public section

namespace Fp2Cbrt

open CostModel

variable {K : Type*} [Field K] [Fintype K] {c : K} [DecidableEq K]

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K

/-- The counted Algorithm 1: `algorithm1G` on the field `K` and `E = K[u]/(u² + c)` with the
counted operations (`fieldOps`), the size `q`, the given chain for `w ^ h`, and the profile and
ninth root of unity of `params`. Its `.val` is the result, its `.cost` the operations performed. -/
@[expose] def algorithm1Run (chain : Chain) (params : PaperParams K) (x : E) :
    Counted (Option E) :=
  algorithm1G (fieldOps K c params.zeta) q chain params.profile x

/-- Algorithm 1 with a given addition chain for `w ^ h`: the result of `algorithm1Run`. -/
@[expose] def algorithm1With (chain : Chain) (params : PaperParams K) (x : E) : Option E :=
  (algorithm1Run chain params x).val

/-- Algorithm 1: the actual table-based axis and fused roots, the paper's exponent,
the binary adjacent-trace ladder, inversion-free recovery, and final verification.
No cube-root routine is supplied by the caller. `defaultChain` selects the Go helper for known
field sizes and uses square-and-multiply elsewhere. Every valid chain gives the same result. -/
@[expose] def algorithm1 (params : PaperParams K) (x : E) : Option E :=
  algorithm1With (defaultChain q) params x

variable [Fact (¬ IsSquare (-c))]

/-- With any chain computing `w ^ h` for the recipe's `h`, the counted program returns what
`algorithm1Direct` returns, on every input. -/
theorem algorithm1With_eq_direct (chain : Chain) (hc : chain.exponent = recipeH q)
    (params : PaperParams K) (x : E) :
    algorithm1With chain params x = algorithm1Direct params x := by
  rw [algorithm1With, algorithm1Run, ← algorithm1Counted_eq_G]
  exact algorithm1Counted_value_direct params chain hc x

/-- `algorithm1` is `algorithm1Direct`. -/
theorem algorithm1_eq_direct (params : PaperParams K) (x : E) :
    algorithm1 params x = algorithm1Direct params x :=
  algorithm1With_eq_direct _ (defaultChain_exponent _) params x

/-- Soundness and completeness of Algorithm 1 with any chain computing `w ^ h`. -/
theorem algorithm1With_spec (chain : Chain) (hc : chain.exponent = recipeH q)
    (params : PaperParams K) : RootSpec (algorithm1With (c := c) chain params) := by
  have h : algorithm1With (c := c) chain params = algorithm1Direct params :=
    funext (algorithm1With_eq_direct chain hc params)
  rw [h]
  exact algorithm1Direct_spec params

/-- Soundness and completeness on every input for every paper profile, including
both ninth-root adjustments. The only precomputed value in a high profile is `ζ`. -/
theorem algorithm1_spec (params : PaperParams K) : RootSpec (algorithm1 (c := c) params) :=
  algorithm1With_spec _ (defaultChain_exponent _) params

end Fp2Cbrt
