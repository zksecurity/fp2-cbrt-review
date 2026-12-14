module

public import Fp2Cbrt.BaseField
import all Fp2Cbrt.BaseField

/-!
# The fused-exponentiation recipe, restated

`Fp2Cbrt.recipe` (`Fp2Cbrt/BaseField.lean`) is private; this file reads it through
`import all Fp2Cbrt.BaseField`. We restate its four components as public functions of `q`
and prove that the library's `fusedTable` and `tableCandidate` are the corresponding
`fusedExp` / `n * (n^h)^s`. We also record the
paper's extraction counts `(S_x, M_x)` (§3.1) and `ε`.
-/

@[expose] public section

namespace CostModel

open Fp2Cbrt

/-- `h`: the chain exponent, `⌊q/9⌋` or `⌊q/27⌋` by class (same branch order as the library). -/
def recipeH (q : ℕ) : ℕ :=
  if q % 9 = 7 then q / 9 else if q % 9 = 4 then q / 9 else if q % 27 = 10 then q / 27
  else q / 27

/-- `s` in `χ = w · t^s`. -/
def recipeS (q : ℕ) : ℕ :=
  if q % 9 = 7 then 1 else if q % 9 = 4 then 2 else if q % 27 = 10 then 2 else 1

/-- `a` in `w⁻¹ = χ^a · t^b`. -/
def recipeA (q : ℕ) : ℕ :=
  if q % 9 = 7 then 5 else if q % 9 = 4 then 2 else if q % 27 = 10 then 8 else 17

/-- `b` in `w⁻¹ = χ^a · t^b`. -/
def recipeB (q : ℕ) : ℕ :=
  if q % 9 = 7 then 4 else if q % 9 = 4 then 5 else if q % 27 = 10 then 11 else 10

/-- `S_x`: squarings of the extraction of `w⁻¹ = χ^a·t^b` from `(χ, t)` (paper §3.1);
for `s = 2` it includes the square `t²` used to form `χ`. -/
def extractS (q : ℕ) : ℕ :=
  if q % 9 = 7 then 4 else if q % 9 = 4 then 3 else if q % 27 = 10 then 6 else 7

/-- `M_x`: multiplications of the extraction of `w⁻¹` (paper §3.1). -/
def extractM (q : ℕ) : ℕ :=
  if q % 9 = 7 then 2 else if q % 9 = 4 then 2 else 3

/-- `ε = 1` iff `q ≡ 1 (mod 9)` (the adjusted profiles). -/
def epsilon (q : ℕ) : ℕ := if q % 9 = 1 then 1 else 0

theorem recipeS_eq_one_of_ne_two {q : ℕ} (h : recipeS q ≠ 2) : recipeS q = 1 := by
  unfold recipeS at *; split_ifs at * <;> simp_all

variable {K : Type*} [Field K] [Fintype K]

/-- The library's helper table is `fusedExp` at the restated recipe. -/
theorem fusedTable_eq (U n : K) :
    fusedTable U n = fusedExp (recipeH (Fintype.card K)) (recipeS (Fintype.card K))
      (recipeA (Fintype.card K)) (recipeB (Fintype.card K)) U n := by
  unfold fusedTable
  unfold recipe
  simp only [recipeH, recipeS, recipeA, recipeB]
  split_ifs <;> rfl

/-- The library's axis candidate is `n · (n^h)^s` at the restated recipe. -/
theorem tableCandidate_eq (n : K) :
    tableCandidate n = n * (n ^ recipeH (Fintype.card K)) ^ recipeS (Fintype.card K) := by
  unfold tableCandidate
  unfold recipe
  simp only [recipeH, recipeS]
  split_ifs <;> rfl

end CostModel
