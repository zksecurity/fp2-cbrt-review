module

public import Fp2Cbrt.Cost.Counted
public import Fp2Cbrt.PaperDirect
import all Fp2Cbrt.BaseField
import all Fp2Cbrt.PaperBase

/-!
# The value of the counted Algorithm 1

For every counted phase of `Fp2Cbrt/Cost/Counted.lean`, its value is the corresponding expression
of the library, and `algorithm1Counted_value_direct`: with any chain computing `w^h` for the
recipe's `h`, the counted algorithm returns `algorithm1Direct`. The costs of the phases are in
`CostModel/Phases.lean` and `CostModel/Theorems.lean`.
-/

public section

namespace CostModel

open Fp2Cbrt QuadraticAlgebra

variable {K : Type*} [Field K] {c : K}

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K
local notation "ι" => algebraMap K E

theorem sq_mul_self' {M : Type*} [Monoid M] (a : M) : a ^ 2 * a = a ^ 3 := by
  rw [pow_succ a 2]

/-! ## Shared primitives -/

@[simp] theorem cmulE_val (z : E) (k : K) : (cmulE z k).val = k • z := by
  ext <;> simp [cmulE, mul_comm]

section DecidableEq

variable [DecidableEq K]

@[simp] theorem checkK_val (n z : K) : (checkK n z).val = checkCube n z := by
  simp [checkK, checkCube, sq_mul_self']

@[simp] theorem checkE_val (x z : E) : (checkE x z).val = checkCube x z := by
  simp [checkE, checkCube, sq_mul_self']

@[simp] theorem adjustK_val (ζ n m0 : K) : (adjustK ζ n m0).val = verifyAndAdjust ζ n m0 := by
  simp only [adjustK, verifyAndAdjust, verifyAndAdjustWith, Counted.bind_val, sqrK_val,
    mulK_val, sq_mul_self']
  split_ifs <;> simp_all

end DecidableEq

/-! ## Step 1: prepare -/

/-- The prepared values in terms of the library's `norm` and `adjacentU`. -/
@[expose] def prepSpec (x : E) : Prep K :=
  let n := x.norm
  let U := adjacentU x n
  ⟨x.re ^ 2, x.im ^ 2 * c, n, x.re * x.im, U, U ^ 2, U ^ 2 * U, U ^ 2 * U * n⟩

@[simp] theorem prepSpec_x0sq (x : E) : (prepSpec x).x0sq = x.re ^ 2 := rfl
@[simp] theorem prepSpec_cx1sq (x : E) : (prepSpec x).cx1sq = x.im ^ 2 * c := rfl
@[simp] theorem prepSpec_n (x : E) : (prepSpec x).n = x.norm := rfl
@[simp] theorem prepSpec_x01 (x : E) : (prepSpec x).x01 = x.re * x.im := rfl
@[simp] theorem prepSpec_U (x : E) : (prepSpec x).U = adjacentU x x.norm := rfl

@[simp] theorem prepareK_val (x : E) : (prepareK x).val = prepSpec x := by
  have hn : x.re ^ 2 + x.im ^ 2 * c = x.norm := by rw [norm_def]; ring
  have hU : (x.re * x.im) ^ 2 * x.norm * (-16 * c) = adjacentU x x.norm := by
    unfold adjacentU; ring
  simp only [prepareK, prepSpec, Counted.bind_val, sqrK_val, cmulK_val, addK_val, mulK_val,
    Counted.pure_val, hn, hU]

/-! ## Step 2: fused exponentiation -/

@[simp] theorem extractK_val (q' : ℕ) (w t : K) : (extractK q' w t).val =
    (w * t ^ recipeS q', (w * t ^ recipeS q') ^ recipeA q' * t ^ recipeB q') := by
  unfold extractK recipeS recipeA recipeB
  split_ifs <;> (simp only [Counted.bind_val, mulK_val, sqrK_val, Counted.pure_val,
    Prod.mk.injEq]; exact ⟨by first | trivial | ring, by ring⟩)

section Fintype

variable [Fintype K]

theorem fusedK_val (chain : Chain) (x : E) (hc : chain.exponent = recipeH q) :
    (fusedK chain (prepSpec x)).val = fusedTable (adjacentU x x.norm) x.norm := by
  rw [fusedTable_eq]
  simp [fusedK, prepSpec, fusedExp, hc]

variable [DecidableEq K]

theorem fusedAdjK_val (params : PaperParams K) (chain : Chain) (x : E)
    (hc : chain.exponent = recipeH q) :
    (fusedAdjK params chain (prepSpec x)).val = paperFused params (adjacentU x x.norm) x.norm := by
  have h := fusedK_val chain x hc
  cases params <;> simp only [fusedAdjK, paperFused, Counted.bind_val, h, Counted.pure_val,
    adjustK_val, prepSpec_n]

end Fintype

/-! ## Steps 3–5 -/

theorem traceK_val (x : E) (ni : K) : (traceK (x.re ^ 2) (x.im ^ 2 * c) ni).val =
    ((projectionCoords x x.norm ni).re, 2 * (projectionCoords x x.norm ni).re) := by
  simp only [traceK, Counted.bind_val, subK_val, mulK_val, dblK_val, Counted.pure_val,
    projectionCoords, norm_def]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- The ladder computes `lucasPair` (its cost is `lucasK_spec` in `CostModel/Phases.lean`). -/
theorem lucasK_val (τ : K) (e : ℕ) : (lucasK τ e).val = lucasPair τ e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [lucasK, lucasPair]
    by_cases h0 : e = 0
    · simp [h0]
    by_cases h1 : e = 1
    · subst h1; simp
    rcases hp : lucasPair τ (e / 2) with ⟨v, w⟩
    have ihv := ih (e / 2) (by omega)
    rw [hp] at ihv
    simp only [h0, h1, ite_false, Counted.bind_val, ihv, mulK_val, subK_val]
    split_ifs <;> simp

/-- Inversion-free recovery agrees with the library's `fastRecover` expression. -/
theorem recoverK_val (x : E) (ni ui m : K) (V : K × K) :
    (recoverK x x.norm (x.re * x.im) ni ui (projectionCoords x x.norm ni).re V m).val =
      x * star (recoverAdjacent (projectionCoords x x.norm ni) V.1 V.2
        (adjacentScale (projectionCoords x x.norm ni).im x.norm ui)) * ι (m ^ 2 * ni) := by
  simp only [recoverK, Counted.bind_val, sqrK_val, mulK_val, dblK_val, subK_val, cmulK_val,
    addK_val, Counted.pure_val]
  ext <;> simp only [re_mul, im_mul, re_star, im_star, algebraMap_re, algebraMap_im,
    recoverAdjacent, adjacentScale, projectionCoords] <;> ring

section Fintype

variable [Fintype K] [DecidableEq K] [Fact (¬ IsSquare (-c))]

theorem verifyK_val (params : PaperParams K) (x z : E) :
    (verifyK params x z).val = paperVerify params x z := by
  cases params with
  | direct _ => simp [verifyK, paperVerify]
  | adjusted _ ζ _ =>
    simp only [verifyK, paperVerify, verifyAndAdjustScalar, verifyAndAdjustWith,
      Counted.bind_val, sqrE_val, mulE_val, sq_mul_self']
    split_ifs <;> simp_all

end Fintype

/-! ## Composite phases -/

section Composite

variable [Fintype K]

/-- The counted axis candidate is `tableCandidate`. -/
theorem candidateK_val (chain : Chain) (a : K) (hc : chain.exponent = recipeH q) :
    (candidateK chain a).val = tableCandidate a := by
  rw [tableCandidate_eq]
  unfold candidateK
  by_cases hs : recipeS q = 2
  · simp [hs, hc]
  · simp [hc, recipeS_eq_one_of_ne_two hs]

theorem recoveredK_val (x : E) (m ni ui : K) :
    (recoveredK x (prepSpec x) m ni ui).val = fastRecover x ((q + 2) / 3) x.norm m ni ui := by
  simp only [recoveredK, Counted.bind_val, prepSpec_x0sq, prepSpec_cx1sq, traceK_val,
    lucasK_val, prepSpec_n, prepSpec_x01, recoverK_val]
  rfl

variable [DecidableEq K] [Fact (¬ IsSquare (-c))]

theorem tailK_val (params : PaperParams K) (x : E) (m ni ui : K) :
    (tailK params x (prepSpec x) m ni ui).val =
      paperVerify params x (fastRecover x ((q + 2) / 3) x.norm m ni ui) := by
  simp only [tailK, Counted.bind_val, recoveredK_val, verifyK_val]

theorem mainK_val (params : PaperParams K) (chain : Chain) (x : E)
    (hc : chain.exponent = recipeH q) :
    (mainK params chain x).val =
      (paperFused params (adjacentU x x.norm) x.norm).bind fun (m, ni, ui) =>
        paperVerify params x (fastRecover x ((q + 2) / 3) x.norm m ni ui) := by
  simp only [mainK, Counted.bind_val, prepareK_val, fusedAdjK_val params chain x hc]
  rcases paperFused params (adjacentU x x.norm) x.norm with _ | ⟨m, ni, ui⟩
  · rfl
  · simp only [Option.bind_some, tailK_val]

theorem baseRootK_val (params : PaperParams K) (chain : Chain) (a : K)
    (hc : chain.exponent = recipeH q) :
    (baseRootK params chain a).val = paperBaseRoot params a := by
  cases params <;> simp [baseRootK, paperBaseRoot, candidateK_val chain a hc]

/-- For every parameter set and every chain computing `w ^ h` with the recipe's `h`, the
counted algorithm returns exactly `algorithm1Direct` on every input. -/
theorem algorithm1Counted_value_direct (params : PaperParams K) (chain : Chain)
    (hc : chain.exponent = recipeH q) (x : E) :
    (algorithm1Counted params chain x).val = algorithm1Direct params x := by
  unfold algorithm1Counted algorithm1Direct
  split_ifs with hi hr
  · simp [baseRootK_val params chain _ hc]
  · simp only [Counted.bind_val, cmulK_val, baseRootK_val params chain _ hc, ← div_eq_mul_inv]
    cases paperBaseRoot params (x.im / -c) <;> simp
  · exact mainK_val params chain x hc

end Composite

end CostModel
