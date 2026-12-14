import CostModel.Run
import CostModel.Bls377

/-!
# The headline theorems for the generic program

`fieldOps`, the bridge `algorithm1Counted_eq_G` and `Fp2Cbrt.algorithm1Run` are in
`Fp2Cbrt/Cost/Bridge.lean` and `Fp2Cbrt/PaperAlgorithm.lean`. Here the headline theorems are
restated for `algorithm1G (fieldOps …)`, so a reader does not need `algorithm1Counted`.
-/

namespace CostModel

open Fp2Cbrt QuadraticAlgebra

variable {K : Type*} [Field K] [DecidableEq K] {c : K}

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K

variable [Fintype K]

/-! ## The headline theorems, for the generic program -/

variable [Fact (¬ IsSquare (-c))]

/-- **Theorem 1 (generic).** For every parameter set and every chain computing `w ^ h` with the
recipe's `h`, the generic algorithm on the real field returns exactly `algorithm1`. -/
theorem algorithm1G_value (params : PaperParams K) (chain : Chain)
    (hc : chain.exponent = recipeH q) (x : E) :
    (algorithm1G (fieldOps K c params.zeta) q chain params.profile x).val =
      algorithm1 params x := by
  rw [← algorithm1Counted_eq_G]; exact algorithm1Counted_value params chain hc x

/-- **Theorem 2 (generic).** Direct profiles, main path, any `ζ`: the cost is exactly the Table 2
total. -/
theorem algorithm1G_cost_direct (h : q % 9 = 4 ∨ q % 9 = 7) (ζ : K) (chain : Chain) (x : E)
    (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    (algorithm1G (fieldOps K c ζ) q chain .direct x).cost =
      ⟨chain.muls + extractM q + Nat.log 2 ((q + 2) / 3) + 25,
        chain.sqrs + extractS q + Nat.log 2 ((q + 2) / 3) + 7, 4,
        2 * Nat.log 2 ((q + 2) / 3) + 9, 1, 1⟩ := by
  have e : algorithm1G (fieldOps K c ζ) q chain .direct x = algorithm1Counted (.direct h) chain x :=
    (algorithm1Counted_eq_G' (.direct h) ζ trivial chain x).symm
  rw [e]
  exact algorithm1Counted_cost_direct h chain x hre him

/-- **Theorem 3 (generic).** Adjusted profiles, main path, `x` a cube, `ζ` a primitive ninth root
of unity: `⟨M_h+M_x+L+26, S_h+S_x+L+8, 4 + C_m, 2L+9, 1, 1⟩` with `C_m ∈ {0, 2, 3}`. -/
theorem algorithm1G_cost_adjusted_cube (h : q % 27 = 10 ∨ q % 27 = 19) (ζ : K)
    (hζ : IsPrimitiveRoot ζ 9) (chain : Chain) (hc : chain.exponent = recipeH q) (x : E)
    (hre : x.re ≠ 0) (him : x.im ≠ 0) (hx : IsCube x) :
    ∃ Cm : ℕ, (Cm = 0 ∨ Cm = 2 ∨ Cm = 3) ∧
      (algorithm1G (fieldOps K c ζ) q chain .adjusted x).cost =
        ⟨chain.muls + extractM q + Nat.log 2 ((q + 2) / 3) + 26,
          chain.sqrs + extractS q + Nat.log 2 ((q + 2) / 3) + 8, 4 + Cm,
          2 * Nat.log 2 ((q + 2) / 3) + 9, 1, 1⟩ := by
  have e : algorithm1G (fieldOps K c ζ) q chain .adjusted x =
      algorithm1Counted (.adjusted h ζ hζ) chain x :=
    (algorithm1Counted_eq_G' (.adjusted h ζ hζ) ζ rfl chain x).symm
  rw [e]
  exact algorithm1Counted_cost_adjusted_cube h ζ hζ chain hc x hre him hx

/-- **Theorem 4 (generic).** On the main path the paper's `W` bounds the weighted cost, for every
parameter set, chain and `x`. -/
theorem algorithm1G_weight_le (params : PaperParams K) (chain : Chain) (x : E)
    (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    (algorithm1G (fieldOps K c params.zeta) q chain params.profile x).cost.weight ≤
      (chain.muls : ℚ) + 4 / 5 * chain.sqrs + extractM q + 4 / 5 * extractS q +
        9 / 5 * Nat.log 2 ((q + 2) / 3) + 178 / 5 + 9 / 5 * epsilon q := by
  rw [← algorithm1Counted_eq_G]; exact algorithm1Counted_weight_le params chain x hre him

/-- **Theorem 6 (generic).** BLS12-377: for any finite field of size `p`, any nonsquare `−c`,
any `ζ` and any `x` with both coordinates nonzero, the generic algorithm on the real field with
`q = p`, the Go chain and the direct profile (the only one possible, `p ≡ 7 mod 9`) costs
`477 M_p, 754 S_p, 4 C_p, 759 A_p, 1 M_{p²}, 1 S_{p²}`, of weight `1085.2`, and returns
`algorithm1`. -/
theorem bls377G_cost (hK : q = bls377P) (ζ : K) (x : E) (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    (algorithm1G (fieldOps K c ζ) bls377P bls377Chain .direct x).cost =
        ⟨477, 754, 4, 759, 1, 1⟩ ∧
      (algorithm1G (fieldOps K c ζ) bls377P bls377Chain .direct x).cost.weight = 5426 / 5 ∧
      (algorithm1G (fieldOps K c ζ) bls377P bls377Chain .direct x).val =
        algorithm1 (.direct (by rw [hK, bls377P_mod_nine]; decide)) x := by
  have h : q % 9 = 4 ∨ q % 9 = 7 := by rw [hK, bls377P_mod_nine]; decide
  have e : algorithm1G (fieldOps K c ζ) bls377P bls377Chain .direct x =
      algorithm1Counted (.direct h) bls377Chain x := by
    rw [algorithm1Counted_eq_G' (.direct h) ζ trivial, hK]; rfl
  rw [e, ← algorithm1Run_eq_counted]
  have cost := bls377_cost hK (.direct h) x hre him
  rw [hK, defaultChain_bls377] at cost
  exact ⟨cost.1, cost.2,
    bls377_value hK (.direct h) x⟩

end CostModel
