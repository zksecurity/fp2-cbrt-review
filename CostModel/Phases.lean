import Fp2Cbrt

/-!
# Value and cost of each phase

For every counted phase, its cost is the corresponding row of the paper's Table 2. Its value
(the corresponding expression of the library) is proved in `Fp2Cbrt/Cost/Values.lean`.
-/

namespace CostModel

open Fp2Cbrt QuadraticAlgebra

variable {K : Type*} [Field K] [DecidableEq K] {c : K}

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K
local notation "ι" => algebraMap K E

-- Phase lemmas mention only the instances they need; the linter would ask for an `omit`
-- on almost every lemma, so it is disabled for this file.
set_option linter.unusedSectionVars false

/-! ## Shared primitives -/

omit [DecidableEq K] in
@[simp] theorem cmulE_cost (z : E) (k : K) : (cmulE z k).cost = ⟨0, 0, 2, 0, 0, 0⟩ := by
  simp [cmulE]

@[simp] theorem checkK_cost (n z : K) : (checkK n z).cost = ⟨1, 1, 0, 0, 0, 0⟩ := by
  simp [checkK]

@[simp] theorem checkE_cost (x z : E) : (checkE x z).cost = ⟨0, 0, 0, 0, 1, 1⟩ := by
  simp [checkE]

/-- Constant multiplications `C_m` of the base-field adjustment: `0`, `2` or `3` on
success, `2` on failure. -/
def adjustC (ζ n m0 : K) : ℕ :=
  if m0 ^ 3 = n then 0 else if m0 ^ 3 * ζ ^ 3 = n then 2
  else if m0 ^ 3 * (ζ ^ 3) ^ 2 = n then 3 else 2

theorem adjustC_le (ζ n m0 : K) : adjustC ζ n m0 ≤ 3 := by
  unfold adjustC; split_ifs <;> omega

theorem adjustC_mem (ζ n m0 : K) : adjustC ζ n m0 = 0 ∨ adjustC ζ n m0 = 2 ∨
    adjustC ζ n m0 = 3 := by
  unfold adjustC; split_ifs <;> simp

@[simp] theorem adjustK_cost (ζ n m0 : K) :
    (adjustK ζ n m0).cost = ⟨1, 1, adjustC ζ n m0, 0, 0, 0⟩ := by
  simp only [adjustK, adjustC, Counted.bind_cost, sqrK_val, mulK_val,
    sq_mul_self', sqrK_cost, mulK_cost]
  split_ifs <;> simp_all


/-! ## Step 1: prepare -/

omit [DecidableEq K] in
@[simp] theorem prepareK_cost (x : E) : (prepareK x).cost = ⟨4, 4, 2, 1, 0, 0⟩ := by
  simp [prepareK]

/-! ## Step 2: fused exponentiation -/

omit [DecidableEq K] in
@[simp] theorem extractK_cost (q' : ℕ) (w t : K) :
    (extractK q' w t).cost = ⟨extractM q' + 1, extractS q', 0, 0, 0, 0⟩ := by
  unfold extractK extractM extractS
  split_ifs <;> simp

section Fintype

variable [Fintype K]

omit [DecidableEq K] in
@[simp] theorem fusedK_cost (chain : Chain) (p : Prep K) : (fusedK chain p).cost =
    ⟨chain.muls + extractM q + 5, chain.sqrs + extractS q, 0, 0, 0, 0⟩ := by
  simp only [fusedK, Counted.bind_cost, Chain.run_cost, extractK_cost, mulK_cost,
    Counted.pure_cost, Cost.zero_def, Cost.mk_add_mk]
  ext <;> simp; omega

@[simp] theorem fusedAdjK_cost_direct (h) (chain : Chain) (p : Prep K) :
    (fusedAdjK (.direct h) chain p).cost = (fusedK chain p).cost := by
  simp [fusedAdjK]

@[simp] theorem fusedAdjK_cost_adjusted (h ζ hζ) (chain : Chain) (p : Prep K) :
    (fusedAdjK (.adjusted h ζ hζ) chain p).cost =
      (fusedK chain p).cost + ⟨1, 1, adjustC ζ p.n (fusedK chain p).val.1, 0, 0, 0⟩ := by
  simp [fusedAdjK]

end Fintype

/-! ## Steps 3–5 -/

omit [DecidableEq K] in
@[simp] theorem traceK_cost (a b ni : K) : (traceK a b ni).cost = ⟨1, 0, 0, 2, 0, 0⟩ := by
  simp [traceK]

/-- The ladder computes `lucasPair` and, for `e ≥ 1`, costs `L M`, `(L+1) S`, `(2L+1) A`
with `L = ⌊log₂ e⌋`. -/
theorem lucasK_spec (τ : K) (e : ℕ) : (lucasK τ e).val = lucasPair τ e ∧
    (e ≠ 0 → (lucasK τ e).cost =
      ⟨Nat.log 2 e, Nat.log 2 e + 1, 0, 2 * Nat.log 2 e + 1, 0, 0⟩) := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [lucasK, lucasPair]
    by_cases h0 : e = 0
    · simp [h0]
    by_cases h1 : e = 1
    · subst h1; simp
    have hlt : e / 2 < e := by omega
    obtain ⟨ihv, ihc⟩ := ih (e / 2) hlt
    have hlog : Nat.log 2 e = Nat.log 2 (e / 2) + 1 := by
      have := Nat.log_div_base 2 e
      have hp : 0 < Nat.log 2 e := Nat.log_pos (by norm_num) (by omega)
      omega
    rcases hp : lucasPair τ (e / 2) with ⟨v, w⟩
    rw [hp] at ihv
    simp only [h0, h1, ite_false, Counted.bind_val, Counted.bind_cost, ihv, mulK_val, subK_val,
      ihc (by omega), mulK_cost, subK_cost]
    refine ⟨?_, fun _ => ?_⟩
    · split_ifs <;> simp
    · rw [hlog]; split_ifs <;> simp <;> omega

omit [DecidableEq K] in
@[simp] theorem recoverK_cost (x : E) (n x01 ni ui h : K) (V : K × K) (m : K) :
    (recoverK x n x01 ni ui h V m).cost = ⟨15, 2, 2, 5, 0, 0⟩ := by
  simp [recoverK]

section Fintype

variable [Fintype K] [Fact (¬ IsSquare (-c))]

/-- Constant multiplications `C_z` of the final verification. -/
def verifyC (params : PaperParams K) (x z : E) : ℕ :=
  match params with
  | .direct _ => 0
  | .adjusted _ ζ _ =>
    if z ^ 3 = x then 0 else if ζ ^ 3 • z ^ 3 = x then 4
    else if (ζ ^ 3) ^ 2 • z ^ 3 = x then 6 else 4

theorem verifyC_le (params : PaperParams K) (x z : E) : verifyC params x z ≤ 6 := by
  cases params <;> simp only [verifyC] <;> (try split_ifs) <;> omega

theorem verifyC_exact (params : PaperParams K) {x z : E} (h : z ^ 3 = x) :
    verifyC params x z = 0 := by
  cases params <;> simp [verifyC, h]

@[simp] theorem verifyK_cost (params : PaperParams K) (x z : E) :
    (verifyK params x z).cost = ⟨0, 0, verifyC params x z, 0, 1, 1⟩ := by
  cases params with
  | direct _ => simp [verifyK, verifyC]
  | adjusted _ ζ _ =>
    simp only [verifyK, verifyC, Counted.bind_cost, sqrE_val, mulE_val,
      sq_mul_self', sqrE_cost, mulE_cost]
    split_ifs <;> simp_all

end Fintype

end CostModel

namespace CostModel

open Fp2Cbrt QuadraticAlgebra

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {c : K}

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K
local notation "ι" => algebraMap K E

/-! ## Composite phases -/

/-- `L = ⌊log₂ e⌋` for the paper's exponent `e = (q+2)/3`. -/
def ladderL (q' : ℕ) : ℕ := Nat.log 2 ((q' + 2) / 3)

omit [DecidableEq K] in
theorem exponent_ne_zero : (q + 2) / 3 ≠ 0 := by
  have := Fintype.card_pos (α := K); omega

@[simp] theorem recoveredK_cost (x : E) (p : Prep K) (m ni ui : K) :
    (recoveredK x p m ni ui).cost =
      ⟨ladderL q + 16, ladderL q + 3, 2, 2 * ladderL q + 8, 0, 0⟩ := by
  simp only [recoveredK, Counted.bind_cost, traceK_cost, (lucasK_spec _ _).2 exponent_ne_zero,
    recoverK_cost, Cost.mk_add_mk, ladderL]
  ext <;> simp <;> omega

variable [Fact (¬ IsSquare (-c))]

@[simp] theorem tailK_cost (params : PaperParams K) (x : E) (p : Prep K) (m ni ui : K) :
    (tailK params x p m ni ui).cost =
      ⟨ladderL q + 16, ladderL q + 3, 2 + verifyC params x (recoveredK x p m ni ui).val,
        2 * ladderL q + 8, 1, 1⟩ := by
  simp only [tailK, Counted.bind_cost, recoveredK_cost, verifyK_cost, Cost.mk_add_mk]

/-- Direct profiles: the main path always runs to the end. -/
theorem mainK_cost_direct (h) (chain : Chain) (x : E) :
    (mainK (.direct h) chain x).cost =
      ⟨chain.muls + extractM q + ladderL q + 25, chain.sqrs + extractS q + ladderL q + 7, 4,
        2 * ladderL q + 9, 1, 1⟩ := by
  simp only [mainK, Counted.bind_cost, prepareK_cost, prepareK_val,
    fusedAdjK_cost_direct, fusedK_cost]
  have hv : (fusedAdjK (.direct h) chain (prepSpec x)).val =
      some (fusedK chain (prepSpec x)).val := rfl
  rw [hv]
  rcases (fusedK chain (prepSpec x)).val with ⟨m, ni, ui⟩
  simp only [tailK_cost, verifyC, Cost.mk_add_mk]
  ext <;> simp <;> omega

/-- Adjusted profiles, base-field adjustment succeeded. -/
theorem mainK_cost_adjusted_some (h ζ hζ) (chain : Chain) (x : E) {m : K}
    (hm : (adjustK ζ x.norm (fusedK chain (prepSpec x)).val.1).val = some m) :
    (mainK (.adjusted h ζ hζ) chain x).cost =
      ⟨chain.muls + extractM q + ladderL q + 26, chain.sqrs + extractS q + ladderL q + 8,
        4 + adjustC ζ x.norm (fusedK chain (prepSpec x)).val.1 +
          verifyC (.adjusted h ζ hζ) x (recoveredK x (prepSpec x) m
            (fusedK chain (prepSpec x)).val.2.1 (fusedK chain (prepSpec x)).val.2.2).val,
        2 * ladderL q + 9, 1, 1⟩ := by
  simp only [mainK, Counted.bind_cost, prepareK_cost, prepareK_val,
    fusedAdjK_cost_adjusted, fusedK_cost, prepSpec_n]
  have hv : (fusedAdjK (.adjusted h ζ hζ) chain (prepSpec x)).val =
      some (m, (fusedK chain (prepSpec x)).val.2) := by
    rw [adjustK_val] at hm
    simp [fusedAdjK, hm]
  rw [hv]
  rcases (fusedK chain (prepSpec x)).val with ⟨m0, ni, ui⟩
  simp only [tailK_cost, Cost.mk_add_mk]
  ext <;> simp <;> omega

omit [Fact (¬ IsSquare (-c))] in
/-- Adjusted profiles, base-field adjustment failed (`n` is not a cube): early stop. -/
theorem mainK_cost_adjusted_none (h ζ hζ) (chain : Chain) (x : E)
    (hm : (adjustK ζ x.norm (fusedK chain (prepSpec x)).val.1).val = none) :
    (mainK (.adjusted h ζ hζ) chain x).cost =
      ⟨chain.muls + extractM q + 10, chain.sqrs + extractS q + 5,
        2 + adjustC ζ x.norm (fusedK chain (prepSpec x)).val.1, 1, 0, 0⟩ := by
  simp only [mainK, Counted.bind_cost, prepareK_cost, prepareK_val,
    fusedAdjK_cost_adjusted, fusedK_cost, prepSpec_n]
  have hv : (fusedAdjK (.adjusted h ζ hζ) chain (prepSpec x)).val = none := by
    rw [adjustK_val] at hm
    simp [fusedAdjK, hm]
  rw [hv]
  ext <;> simp <;> omega

end CostModel
