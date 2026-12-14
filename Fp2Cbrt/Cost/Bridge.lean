module

public import Fp2Cbrt.Cost.Generic

/-!
# The generic algorithm instantiated with the real field

`fieldOps K c ζ` interprets the interface `Ops` with the counted primitives of
`Fp2Cbrt/Cost/Cost.lean` on `K` and `E = K[i]/(i² + c)`, and each `Const` name with the actual
constant. The bridge `algorithm1Counted_eq_G` proves that the concrete counted algorithm *is*
`algorithm1G (fieldOps …)`, as `Counted` values (same value and same cost).
`Fp2Cbrt.algorithm1Run` (`Fp2Cbrt/PaperAlgorithm.lean`) is `algorithm1G (fieldOps …)`.
-/

@[expose] public section

namespace CostModel

open Fp2Cbrt QuadraticAlgebra

/-- The value of each named constant, given `c` and a ninth root of unity `ζ`.
-- CHOICE: `zetaSix` is interpreted as `(ζ³)²`, literally the constant `adjustK`/`verifyK` use,
-- so the bridge holds by unfolding (it is `ζ⁶` by `pow_mul`). -/
def Const.eval {K : Type*} [Field K] (c ζ : K) : Const → K
  | .c => c
  | .negSixteenC => -16 * c
  | .negCInv => (-c)⁻¹
  | .zeta => ζ
  | .zetaSq => ζ ^ 2
  | .zetaCube => ζ ^ 3
  | .zetaSix => (ζ ^ 3) ^ 2

theorem Const.eval_zetaSix {K : Type*} [Field K] (c ζ : K) : Const.eval c ζ .zetaSix = ζ ^ 6 := by
  simp [Const.eval, ← pow_mul]

/-- The interface on the real field: counted operations are the counted primitives,
`cmul x k` is `cmulK x (k.eval c ζ)`, comparisons decide equality. -/
def fieldOps (K : Type*) [Field K] [DecidableEq K] (c ζ : K) :
    Ops Counted K (QuadraticAlgebra K (-c) 0) where
  mul := mulK
  sqr := sqrK
  add := addK
  sub := subK
  dbl := dblK
  cmul x k := cmulK x (k.eval c ζ)
  mulE := mulE
  sqrE := sqrE
  eq a b := decide (a = b)
  eqE a b := decide (a = b)
  neg a := -a
  mk a b := ⟨a, b⟩
  re := QuadraticAlgebra.re
  im := QuadraticAlgebra.im
  zero := 0
  one := 1
  two := 2

section FieldOps

variable {K : Type*} [Field K] [DecidableEq K] (c ζ : K)

@[simp] theorem fieldOps_eq (a b : K) : (fieldOps K c ζ).eq a b = decide (a = b) := rfl
@[simp] theorem fieldOps_re (z : QuadraticAlgebra K (-c) 0) : (fieldOps K c ζ).re z = z.re := rfl
@[simp] theorem fieldOps_im (z : QuadraticAlgebra K (-c) 0) : (fieldOps K c ζ).im z = z.im := rfl
@[simp] theorem fieldOps_zero : (fieldOps K c ζ).zero = 0 := rfl

end FieldOps

/-- The profile of a parameter set. -/
def _root_.Fp2Cbrt.PaperParams.profile {K : Type*} [Field K] [Fintype K] : PaperParams K → Profile
  | .direct _ => .direct
  | .adjusted _ _ _ => .adjusted

/-- The ninth root of unity of a parameter set; `1` (never used) for the direct profiles. -/
def _root_.Fp2Cbrt.PaperParams.zeta {K : Type*} [Field K] [Fintype K] : PaperParams K → K
  | .direct _ => 1
  | .adjusted _ ζ _ => ζ

/-- `ζ` is the right root for `params`: anything for the direct profiles (the generic program
never multiplies by a ζ-constant there, as the bridge shows), the parameter's ζ otherwise. -/
def ZetaFor {K : Type*} [Field K] [Fintype K] : PaperParams K → K → Prop
  | .direct _, _ => True
  | .adjusted _ ζ' _, ζ => ζ = ζ'

theorem zetaFor_zeta {K : Type*} [Field K] [Fintype K] (params : PaperParams K) :
    ZetaFor params params.zeta := by
  cases params <;> trivial

theorem ite_decide {α : Sort*} (p : Prop) [Decidable p] (x y : α) :
    (if decide p = true then x else y) = if p then x else y := by
  by_cases h : p <;> simp [h]

variable {K : Type*} [Field K] [DecidableEq K] {c : K}

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K

/-! ## Phase by phase -/

section Phases

variable (ζ : K)

theorem cmulE_eq_G (z : E) (k : Const) :
    cmulE z (k.eval c ζ) = (fieldOps K c ζ).cmulE z k := rfl

theorem checkK_eq_G (n z : K) : checkK n z = (fieldOps K c ζ).checkG n z := by
  simp only [checkK, Ops.checkG, fieldOps, decide_eq_true_eq]

theorem checkE_eq_G (x z : E) : checkE x z = (fieldOps K c ζ).checkEG x z := by
  simp only [checkE, Ops.checkEG, fieldOps, decide_eq_true_eq]

theorem adjustK_eq_G (n m0 : K) : adjustK ζ n m0 = (fieldOps K c ζ).adjustG n m0 := by
  simp only [adjustK, Ops.adjustG, fieldOps, decide_eq_true_eq, Const.eval]

theorem stepG_eq (rs : List K) (s : Step) : s.runK rs = (fieldOps K c ζ).stepG rs s := by
  cases s <;> rfl

theorem runFromG_eq (ch : Chain) (rs : List K) :
    Chain.runFrom ch rs = (fieldOps K c ζ).runFromG ch rs := by
  induction ch generalizing rs with
  | nil => rfl
  | cons s ss ih => simp only [Chain.runFrom, Ops.runFromG, stepG_eq (c := c) ζ, ih]

theorem runG_eq (ch : Chain) (w : K) : ch.run w = ch.runG (fieldOps K c ζ) w := by
  simp only [Chain.run, Chain.runG, runFromG_eq (c := c) ζ]; rfl

theorem prepareK_eq_G (x : E) : prepareK x = (fieldOps K c ζ).prepareG x := rfl

theorem extractK_eq_G (q' : ℕ) (w t : K) :
    extractK q' w t = (fieldOps K c ζ).extractG q' w t := rfl

theorem fusedK_eq_G [Fintype K] (chain : Chain) (p : Prep K) :
    fusedK chain p = (fieldOps K c ζ).fusedG q chain p := by
  simp only [fusedK, Ops.fusedG, runG_eq (c := c) ζ]; rfl

theorem fusedAdjK_eq_G [Fintype K] (params : PaperParams K) (hζ : ZetaFor params ζ)
    (chain : Chain) (p : Prep K) :
    fusedAdjK params chain p = (fieldOps K c ζ).fusedAdjG q params.profile chain p := by
  cases params with
  | direct h => simp only [fusedAdjK, Ops.fusedAdjG, fusedK_eq_G (c := c) ζ, PaperParams.profile]
  | adjusted h ζ' _ =>
    cases (hζ : ζ = ζ')
    simp only [fusedAdjK, Ops.fusedAdjG, fusedK_eq_G (c := c) ζ, PaperParams.profile,
      adjustK_eq_G (c := c) ζ]

theorem traceK_eq_G (x0sq cx1sq ni : K) :
    traceK x0sq cx1sq ni = (fieldOps K c ζ).traceG x0sq cx1sq ni := rfl

/-- The ladder, by strong induction on the exponent (both are well-founded recursions). -/
theorem lucasK_eq_G (τ : K) (e : ℕ) : lucasK τ e = (fieldOps K c ζ).lucasG τ e := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    rw [lucasK, Ops.lucasG]
    split_ifs with h0 h1
    · rfl
    · rfl
    all_goals rw [ih (e / 2) (by omega)]; rfl

theorem recoverK_eq_G (x : E) (n x01 ni ui halfTau : K) (V : K × K) (m : K) :
    recoverK x n x01 ni ui halfTau V m =
      (fieldOps K c ζ).recoverG x n x01 ni ui halfTau V m := rfl

theorem verifyK_eq_G [Fintype K] (params : PaperParams K) (hζ : ZetaFor params ζ) (x z : E) :
    verifyK params x z = (fieldOps K c ζ).verifyG params.profile x z := by
  cases params with
  | direct h => exact checkE_eq_G ζ x z
  | adjusted h ζ' _ =>
    cases (hζ : ζ = ζ')
    simp only [verifyK, Ops.verifyG, PaperParams.profile, fieldOps, decide_eq_true_eq]
    rfl

theorem recoveredK_eq_G [Fintype K] (x : E) (p : Prep K) (m ni ui : K) :
    recoveredK x p m ni ui = (fieldOps K c ζ).recoveredG q x p m ni ui := by
  simp only [recoveredK, Ops.recoveredG, lucasK_eq_G (c := c) ζ]; rfl

theorem tailK_eq_G [Fintype K] (params : PaperParams K) (hζ : ZetaFor params ζ) (x : E)
    (p : Prep K) (m ni ui : K) :
    tailK params x p m ni ui = (fieldOps K c ζ).tailG q params.profile x p m ni ui := by
  simp only [tailK, Ops.tailG, recoveredK_eq_G ζ, verifyK_eq_G ζ params hζ]

theorem mainK_eq_G [Fintype K] (params : PaperParams K) (hζ : ZetaFor params ζ)
    (chain : Chain) (x : E) :
    mainK params chain x = (fieldOps K c ζ).mainG q chain params.profile x := by
  simp only [mainK, Ops.mainG, prepareK_eq_G ζ, fusedAdjK_eq_G (c := c) ζ params hζ,
    tailK_eq_G ζ params hζ]; rfl

theorem candidateK_eq_G [Fintype K] (chain : Chain) (a : K) :
    candidateK chain a = (fieldOps K c ζ).candidateG q chain a := by
  simp only [candidateK, Ops.candidateG, runG_eq (c := c) ζ]; rfl

theorem baseRootK_eq_G [Fintype K] (params : PaperParams K) (hζ : ZetaFor params ζ)
    (chain : Chain) (a : K) :
    baseRootK params chain a = (fieldOps K c ζ).baseRootG q chain params.profile a := by
  cases params with
  | direct h =>
    simp only [baseRootK, Ops.baseRootG, candidateK_eq_G (c := c) ζ, PaperParams.profile,
      checkK_eq_G (c := c) ζ]
  | adjusted h ζ' _ =>
    cases (hζ : ζ = ζ')
    simp only [baseRootK, Ops.baseRootG, candidateK_eq_G (c := c) ζ, PaperParams.profile,
      adjustK_eq_G (c := c) ζ]

end Phases

/-! ## The bridge -/

variable [Fintype K]

/-- **Bridge (general form).** The concrete counted algorithm is the generic one run on the
real field, for every parameter set, chain and input, and every `ζ` compatible with the
parameters (any `ζ` in the direct profiles). Equality of `Counted` values: same result and
same cost. -/
theorem algorithm1Counted_eq_G' (params : PaperParams K) (ζ : K) (hζ : ZetaFor params ζ)
    (chain : Chain) (x : E) :
    algorithm1Counted params chain x =
      algorithm1G (fieldOps K c ζ) q chain params.profile x := by
  unfold algorithm1Counted algorithm1G
  simp only [fieldOps_eq, fieldOps_re, fieldOps_im, fieldOps_zero, decide_eq_true_eq]
  split_ifs
  · rw [baseRootK_eq_G (c := c) ζ params hζ]; rfl
  · simp only [baseRootK_eq_G (c := c) ζ params hζ, checkE_eq_G ζ]; rfl
  · exact mainK_eq_G ζ params hζ chain x

/-- **Bridge.** `algorithm1Counted params chain x = algorithm1G (fieldOps K c ζ) q chain
profile x` with `ζ` and the profile read off `params`. -/
theorem algorithm1Counted_eq_G (params : PaperParams K) (chain : Chain) (x : E) :
    algorithm1Counted params chain x =
      algorithm1G (fieldOps K c params.zeta) q chain params.profile x :=
  algorithm1Counted_eq_G' params _ (zetaFor_zeta params) chain x

/-- In the direct profiles the generic program never uses a ζ-constant: its result and cost do
not depend on the `ζ` given to `fieldOps`. -/
theorem algorithm1G_direct_zeta_irrel (h : q % 9 = 4 ∨ q % 9 = 7) (ζ ζ' : K) (chain : Chain)
    (x : E) :
    algorithm1G (fieldOps K c ζ) q chain .direct x =
      algorithm1G (fieldOps K c ζ') q chain .direct x :=
  (algorithm1Counted_eq_G' (.direct h) ζ trivial chain x).symm.trans
    (algorithm1Counted_eq_G' (.direct h) ζ' trivial chain x)

end CostModel
