import CostModel.Phases

/-!
# Main theorems: the counted Algorithm 1 against `Fp2Cbrt.algorithm1` and Table 2

Notation in the statements (paper §4): `q = |K|`, `e = (q+2)/3`, `L = Nat.log 2 e`,
`(S_h, M_h) = (chain.sqrs, chain.muls)`, `(S_x, M_x) = (extractS q, extractM q)`,
`ε = epsilon q` (`1` iff `q ≡ 1 mod 9`).
-/

namespace CostModel

open Fp2Cbrt QuadraticAlgebra

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {c : K} [Fact (¬ IsSquare (-c))]

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K

theorem epsilon_direct {q' : ℕ} (h : q' % 9 = 4 ∨ q' % 9 = 7) : epsilon q' = 0 := by
  unfold epsilon; split_ifs <;> omega

theorem epsilon_adjusted {q' : ℕ} (h : q' % 27 = 10 ∨ q' % 27 = 19) : epsilon q' = 1 := by
  unfold epsilon; split_ifs <;> omega

theorem weight_mk (a b c d e f : ℕ) :
    Cost.weight ⟨a, b, c, d, e, f⟩ = a + 4 / 5 * b + 3 * e + 2 * f := rfl

/-- **Theorem 1.** For every parameter set and every chain computing `w ^ h` with the
recipe's `h`, the counted algorithm returns exactly `algorithm1` on every input. -/
theorem algorithm1Counted_value (params : PaperParams K) (chain : Chain)
    (hc : chain.exponent = recipeH (Fintype.card K)) (x : QuadraticAlgebra K (-c) 0) :
    (algorithm1Counted params chain x).val = algorithm1 params x := by
  rw [algorithm1Counted_value_direct params chain hc, algorithm1_eq_direct]

/-- **Theorem 2.** Direct profiles (`q ≡ 4, 7 mod 9`), main path: the cost is exactly the
Table 2 total `⟨M_h+M_x+L+25, S_h+S_x+L+7, 4, 2L+9, 1, 1⟩` (any chain, any such `x`,
cube or not). -/
theorem algorithm1Counted_cost_direct (h : q % 9 = 4 ∨ q % 9 = 7) (chain : Chain)
    (x : QuadraticAlgebra K (-c) 0) (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    (algorithm1Counted (.direct h) chain x).cost =
      ⟨chain.muls + extractM q + Nat.log 2 ((q + 2) / 3) + 25,
        chain.sqrs + extractS q + Nat.log 2 ((q + 2) / 3) + 7, 4,
        2 * Nat.log 2 ((q + 2) / 3) + 9, 1, 1⟩ := by
  simp only [algorithm1Counted, him, hre, ite_false]
  exact mainK_cost_direct h chain x

/-- In the adjusted profiles, if `x` is a cube then the base-field adjustment succeeds and the
recovered candidate is an exact cube root (so the final verification uses no constant). -/
theorem adjusted_cube_facts (h : q % 27 = 10 ∨ q % 27 = 19) (ζ : K) (hζ : IsPrimitiveRoot ζ 9)
    (chain : Chain) (hc : chain.exponent = recipeH q) (x : E) (hre : x.re ≠ 0)
    (him : x.im ≠ 0) (hx : IsCube x) :
    ∃ m, (adjustK ζ x.norm (fusedK chain (prepSpec x)).val.1).val = some m ∧
      verifyC (.adjusted h ζ hζ) x (recoveredK x (prepSpec x) m
        (fusedK chain (prepSpec x)).val.2.1 (fusedK chain (prepSpec x)).val.2.2).val = 0 := by
  have hx0 : x ≠ 0 := fun h0 => hre (h0 ▸ rfl)
  have hn : x.norm ≠ 0 := norm_eq_zero_iff_eq_zero.not.mpr hx0
  have ht := two_ne_zero_of_nonsquare (c := c)
  have hU := adjacentU_ne_zero x ht hre him
  have hnc := ((quadratic_cube_iff hx0).mp hx).1
  obtain ⟨m, hm, hm3⟩ := paperFused_complete (.adjusted h ζ hζ) hU hn hnc
  rw [paperFused, ← fusedK_val chain x hc, Option.map_eq_some_iff] at hm
  obtain ⟨m', hadj, hpair⟩ := hm
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨rfl, h2⟩ := hpair
  refine ⟨m', by rw [adjustK_val]; exact hadj, verifyC_exact _ ?_⟩
  have hγ : ((x / star x) ^ ((q + 2) / 3)) ^ 3 = x / star x := by
    rw [← pow_mul, show (q + 2) / 3 * 3 = (q + 1) + 1 by omega, pow_succ,
      torusProjection_pow_card hx0, one_mul]
  rw [recoveredK_val, h2]
  exact fastRecover_cube x _ ht hre him hm3 hγ

/-- **Theorem 3.** Adjusted profiles (`q ≡ 10, 19 mod 27`), main path, `x` a cube: the cost
is `⟨M_h+M_x+L+26, S_h+S_x+L+8, 4 + C_m, 2L+9, 1, 1⟩` with `C_m ∈ {0, 2, 3}`
(`C_z = 0` because the candidate is exact). -/
theorem algorithm1Counted_cost_adjusted_cube (h : q % 27 = 10 ∨ q % 27 = 19) (ζ : K)
    (hζ : IsPrimitiveRoot ζ 9) (chain : Chain) (hc : chain.exponent = recipeH q)
    (x : QuadraticAlgebra K (-c) 0) (hre : x.re ≠ 0) (him : x.im ≠ 0) (hx : IsCube x) :
    ∃ Cm : ℕ, (Cm = 0 ∨ Cm = 2 ∨ Cm = 3) ∧
      (algorithm1Counted (.adjusted h ζ hζ) chain x).cost =
        ⟨chain.muls + extractM q + Nat.log 2 ((q + 2) / 3) + 26,
          chain.sqrs + extractS q + Nat.log 2 ((q + 2) / 3) + 8, 4 + Cm,
          2 * Nat.log 2 ((q + 2) / 3) + 9, 1, 1⟩ := by
  obtain ⟨m, hm, hz⟩ := adjusted_cube_facts h ζ hζ chain hc x hre him hx
  refine ⟨_, adjustC_mem ζ x.norm (fusedK chain (prepSpec x)).val.1, ?_⟩
  simp only [algorithm1Counted, him, hre, ite_false]
  rw [mainK_cost_adjusted_some h ζ hζ chain x hm, hz]
  rfl


/-- **Theorem 4.** On the main path the paper's
`W = M_h + 0.8 S_h + M_x + 0.8 S_x + 1.8 L + 35.6 + 1.8 ε` is an upper bound on the weighted
cost, for every parameter set, every chain and every `x` (non-cubes may stop early). -/
theorem algorithm1Counted_weight_le (params : PaperParams K) (chain : Chain)
    (x : QuadraticAlgebra K (-c) 0) (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    (algorithm1Counted params chain x).cost.weight ≤
      (chain.muls : ℚ) + 4 / 5 * chain.sqrs + extractM q + 4 / 5 * extractS q +
        9 / 5 * Nat.log 2 ((q + 2) / 3) + 178 / 5 + 9 / 5 * epsilon q := by
  simp only [algorithm1Counted, him, hre, ite_false]
  cases params with
  | direct h =>
    rw [mainK_cost_direct h chain x, weight_mk, epsilon_direct h, ladderL]
    push_cast; linarith
  | adjusted h ζ hζ =>
    rw [epsilon_adjusted h]
    rcases hm : (adjustK ζ x.norm (fusedK chain (prepSpec x)).val.1).val with _ | m
    · rw [mainK_cost_adjusted_none h ζ hζ chain x hm, weight_mk]
      push_cast
      have : (0 : ℚ) ≤ Nat.log 2 ((q + 2) / 3) := Nat.cast_nonneg _
      linarith
    · rw [mainK_cost_adjusted_some h ζ hζ chain x hm, weight_mk, ladderL]
      push_cast; linarith

/-- **Theorem 5 (direct).** In the setting of Theorem 2 the weighted cost equals the
paper's `W` (with `ε = 0`). -/
theorem algorithm1Counted_weight_direct (h : q % 9 = 4 ∨ q % 9 = 7) (chain : Chain)
    (x : QuadraticAlgebra K (-c) 0) (hre : x.re ≠ 0) (him : x.im ≠ 0) :
    (algorithm1Counted (.direct h) chain x).cost.weight =
      (chain.muls : ℚ) + 4 / 5 * chain.sqrs + extractM q + 4 / 5 * extractS q +
        9 / 5 * Nat.log 2 ((q + 2) / 3) + 178 / 5 + 9 / 5 * epsilon q := by
  rw [algorithm1Counted_cost_direct h chain x hre him, weight_mk, epsilon_direct h]
  push_cast; ring

/-- **Theorem 5 (adjusted).** In the setting of Theorem 3 the weighted cost equals the
paper's `W` (with `ε = 1`). -/
theorem algorithm1Counted_weight_adjusted_cube (h : q % 27 = 10 ∨ q % 27 = 19) (ζ : K)
    (hζ : IsPrimitiveRoot ζ 9) (chain : Chain) (hc : chain.exponent = recipeH q)
    (x : QuadraticAlgebra K (-c) 0) (hre : x.re ≠ 0) (him : x.im ≠ 0) (hx : IsCube x) :
    (algorithm1Counted (.adjusted h ζ hζ) chain x).cost.weight =
      (chain.muls : ℚ) + 4 / 5 * chain.sqrs + extractM q + 4 / 5 * extractS q +
        9 / 5 * Nat.log 2 ((q + 2) / 3) + 178 / 5 + 9 / 5 * epsilon q := by
  obtain ⟨Cm, -, hcost⟩ := algorithm1Counted_cost_adjusted_cube h ζ hζ chain hc x hre him hx
  rw [hcost, weight_mk, epsilon_adjusted h]
  push_cast; ring

end CostModel
