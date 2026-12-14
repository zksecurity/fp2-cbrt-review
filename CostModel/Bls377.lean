import CostModel.Run
import CostModel.Bls377Chain

/-!
# BLS12-377: the paper's worked example (ePrint 2026/392, p. 14)

The chain `bls377Chain` is the mechanical translation of the Go addition chain
`ExpByCbrtHelperQMinus7Div9` (`fp/pp377/element_exp.go`). Its exponent and operation counts
are checked by kernel reduction (`decide +kernel`; no `native_decide`).
-/

namespace CostModel

open Fp2Cbrt

/-- The BLS12-377 base-field prime (`q[base10]` in `fp/pp377/element.go`). -/
def bls377P : ℕ :=
  258664426012969094010652733694893533536393512754914660539884262666720468348340822774968888139573360124440321458177

theorem bls377P_mod_nine : bls377P % 9 = 7 := by decide +kernel

/-- The Go chain computes `w ^ ((p − 7)/9)`. -/
theorem bls377Chain_exponent : bls377Chain.exponent = (bls377P - 7) / 9 := by decide +kernel

/-- `S_h = 368`. -/
theorem bls377Chain_sqrs : bls377Chain.sqrs = 368 := by decide +kernel

/-- `M_h = 75`. -/
theorem bls377Chain_muls : bls377Chain.muls = 75 := by decide +kernel

/-- The chain exponent is the recipe's `h = ⌊p/9⌋`, as Theorem 1 requires. -/
theorem bls377Chain_exponent_recipe : bls377Chain.exponent = recipeH bls377P := by
  rw [bls377Chain_exponent]; decide +kernel

theorem bls377_extractM : extractM bls377P = 2 := by decide +kernel
theorem bls377_extractS : extractS bls377P = 4 := by decide +kernel
theorem bls377_epsilon : epsilon bls377P = 0 := by decide +kernel

/-- `L = ⌊log₂ ((p+2)/3)⌋ = 375`. -/
theorem bls377_ladderL : Nat.log 2 ((bls377P + 2) / 3) = 375 :=
  (Nat.log_eq_iff (Or.inl (by decide))).2 ⟨by decide +kernel, by decide +kernel⟩

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {c : K} [Fact (¬ IsSquare (-c))]

/-- On a field of size `p` `algorithm1With` with the Go chain is `algorithm1`. -/
theorem bls377_value (hK : Fintype.card K = bls377P) (params : PaperParams K)
    (x : QuadraticAlgebra K (-c) 0) :
    algorithm1With bls377Chain params x = algorithm1 params x :=
  algorithm1With_value bls377Chain (by rw [hK]; exact bls377Chain_exponent_recipe) params x

/-- **Theorem 6.** For any finite field `K` with `|K| = p` (the BLS12-377 prime), any
nonsquare `−c`, any parameter set (necessarily direct, since `p ≡ 7 mod 9`) and any `x` with
both coordinates nonzero, the counted Algorithm 1 (`algorithm1Run`) with the Go chain costs
`477 M_p, 754 S_p, 4 C_p, 759 A_p, 1 M_{p²}, 1 S_{p²}`, of weight exactly `1085.2`.
Primality of `p` is not proved; if `p` were not prime the statement would be vacuous. -/
theorem bls377_cost (hK : Fintype.card K = bls377P) (params : PaperParams K)
    (x : QuadraticAlgebra K (-c) 0) (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    (algorithm1Run bls377Chain params x).cost = ⟨477, 754, 4, 759, 1, 1⟩ ∧
      (algorithm1Run bls377Chain params x).cost.weight = 5426 / 5 := by
  have hcost : (algorithm1Run bls377Chain params x).cost = ⟨477, 754, 4, 759, 1, 1⟩ := by
    cases params with
    | adjusted h ζ hζ =>
      have := bls377P_mod_nine
      rw [hK] at h; omega
    | direct h =>
      rw [algorithm1Run_cost_direct h bls377Chain x hre him, hK, bls377_extractM,
        bls377_extractS, bls377_ladderL, bls377Chain_muls, bls377Chain_sqrs]
  refine ⟨hcost, ?_⟩
  rw [hcost, weight_mk]
  norm_num

end CostModel
