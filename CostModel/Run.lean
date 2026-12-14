import CostModel.Theorems

/-!
# The headline theorems for `Fp2Cbrt.algorithm1Run`

`Fp2Cbrt.algorithm1 params x` is by definition `(algorithm1Run (defaultChain q) params x).val`, the
value of the counted program. Here the value and cost theorems are stated for `algorithm1Run`
with an arbitrary chain; `algorithm1Run_eq_counted` (the bridge of `Fp2Cbrt/Cost/Bridge.lean`)
reduces them to the theorems about `algorithm1Counted` in `CostModel/Theorems.lean`.

Notation as there: `q = |K|`, `L = Nat.log 2 ((q+2)/3)`, `(S_h, M_h) = (chain.sqrs, chain.muls)`,
`(S_x, M_x) = (extractS q, extractM q)`, `ε = epsilon q`.
-/

namespace CostModel

open Fp2Cbrt QuadraticAlgebra

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {c : K}

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K

/-- `algorithm1Run` is the hand-written counted program `algorithm1Counted`, as `Counted` values
(same result, same cost). -/
theorem algorithm1Run_eq_counted (chain : Chain) (params : PaperParams K) (x : E) :
    algorithm1Run chain params x = algorithm1Counted params chain x :=
  (algorithm1Counted_eq_G params chain x).symm

variable [Fact (¬ IsSquare (-c))]

/-- With any chain computing `w ^ h` for the recipe's `h`, Algorithm 1 returns `algorithm1`. -/
theorem algorithm1With_value (chain : Chain) (hc : chain.exponent = recipeH q)
    (params : PaperParams K) (x : E) : algorithm1With chain params x = algorithm1 params x := by
  rw [algorithm1With_eq_direct chain hc, algorithm1_eq_direct]

/-- Direct profiles (`q ≡ 4, 7 mod 9`), main path: the cost is exactly the Table 2 total
`⟨M_h+M_x+L+25, S_h+S_x+L+7, 4, 2L+9, 1, 1⟩` (any chain, any such `x`, cube or not). -/
theorem algorithm1Run_cost_direct (h : q % 9 = 4 ∨ q % 9 = 7) (chain : Chain) (x : E)
    (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    (algorithm1Run chain (.direct h) x).cost =
      ⟨chain.muls + extractM q + Nat.log 2 ((q + 2) / 3) + 25,
        chain.sqrs + extractS q + Nat.log 2 ((q + 2) / 3) + 7, 4,
        2 * Nat.log 2 ((q + 2) / 3) + 9, 1, 1⟩ := by
  rw [algorithm1Run_eq_counted]; exact algorithm1Counted_cost_direct h chain x hre him

/-- Adjusted profiles (`q ≡ 10, 19 mod 27`), main path, `x` a cube: the cost is
`⟨M_h+M_x+L+26, S_h+S_x+L+8, 4 + C_m, 2L+9, 1, 1⟩` with `C_m ∈ {0, 2, 3}`. -/
theorem algorithm1Run_cost_adjusted_cube (h : q % 27 = 10 ∨ q % 27 = 19) (ζ : K)
    (hζ : IsPrimitiveRoot ζ 9) (chain : Chain) (hc : chain.exponent = recipeH q) (x : E)
    (hre : x.re ≠ 0) (him : x.im ≠ 0) (hx : IsCube x) :
    ∃ Cm : ℕ, (Cm = 0 ∨ Cm = 2 ∨ Cm = 3) ∧
      (algorithm1Run chain (.adjusted h ζ hζ) x).cost =
        ⟨chain.muls + extractM q + Nat.log 2 ((q + 2) / 3) + 26,
          chain.sqrs + extractS q + Nat.log 2 ((q + 2) / 3) + 8, 4 + Cm,
          2 * Nat.log 2 ((q + 2) / 3) + 9, 1, 1⟩ := by
  rw [algorithm1Run_eq_counted]
  exact algorithm1Counted_cost_adjusted_cube h ζ hζ chain hc x hre him hx

/-- On the main path the paper's `W = M_h + 0.8 S_h + M_x + 0.8 S_x + 1.8 L + 35.6 + 1.8 ε`
bounds the weighted cost, for every parameter set, chain and `x` (non-cubes may stop early). -/
theorem algorithm1Run_weight_le (params : PaperParams K) (chain : Chain) (x : E)
    (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    (algorithm1Run chain params x).cost.weight ≤
      (chain.muls : ℚ) + 4 / 5 * chain.sqrs + extractM q + 4 / 5 * extractS q +
        9 / 5 * Nat.log 2 ((q + 2) / 3) + 178 / 5 + 9 / 5 * epsilon q := by
  rw [algorithm1Run_eq_counted]; exact algorithm1Counted_weight_le params chain x hre him

/-- In the setting of `algorithm1Run_cost_direct` the weighted cost equals `W` (`ε = 0`). -/
theorem algorithm1Run_weight_direct (h : q % 9 = 4 ∨ q % 9 = 7) (chain : Chain) (x : E)
    (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    (algorithm1Run chain (.direct h) x).cost.weight =
      (chain.muls : ℚ) + 4 / 5 * chain.sqrs + extractM q + 4 / 5 * extractS q +
        9 / 5 * Nat.log 2 ((q + 2) / 3) + 178 / 5 + 9 / 5 * epsilon q := by
  rw [algorithm1Run_eq_counted]; exact algorithm1Counted_weight_direct h chain x hre him

/-- In the setting of `algorithm1Run_cost_adjusted_cube` the weighted cost equals `W`
(`ε = 1`). -/
theorem algorithm1Run_weight_adjusted_cube (h : q % 27 = 10 ∨ q % 27 = 19) (ζ : K)
    (hζ : IsPrimitiveRoot ζ 9) (chain : Chain) (hc : chain.exponent = recipeH q) (x : E)
    (hre : x.re ≠ 0) (him : x.im ≠ 0) (hx : IsCube x) :
    (algorithm1Run chain (.adjusted h ζ hζ) x).cost.weight =
      (chain.muls : ℚ) + 4 / 5 * chain.sqrs + extractM q + 4 / 5 * extractS q +
        9 / 5 * Nat.log 2 ((q + 2) / 3) + 178 / 5 + 9 / 5 * epsilon q := by
  rw [algorithm1Run_eq_counted]
  exact algorithm1Counted_weight_adjusted_cube h ζ hζ chain hc x hre him hx

end CostModel
