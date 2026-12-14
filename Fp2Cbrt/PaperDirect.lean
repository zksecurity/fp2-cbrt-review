module

public import Fp2Cbrt.Fast
public import Fp2Cbrt.NinthRoot
public import Fp2Cbrt.PaperBase

/-!
# Algorithm 1 with plain field operations

`algorithm1Direct` is Algorithm 1 written directly with field operations, and
`algorithm1Direct_spec` proves it sound and complete. `Fp2Cbrt.algorithm1`
(`Fp2Cbrt/PaperAlgorithm.lean`) is defined as the value of the counted program; it equals
`algorithm1Direct` (`algorithm1With_eq_direct`), which is how its specification is proved.
-/

public section

namespace Fp2Cbrt

variable {K : Type*} [Field K] [Fintype K] {c : K}

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K
local notation "ι" => algebraMap K E
local notation "u" => (QuadraticAlgebra.omega : E)

/-- All and only the four table classes admit certified Algorithm 1 parameters.
The primitive root can be supplied once per field, not once per input. -/
theorem paperParams_nonempty_iff : Nonempty (PaperParams K) ↔
    q % 9 = 4 ∨ q % 9 = 7 ∨ q % 27 = 10 ∨ q % 27 = 19 := by
  constructor
  · rintro ⟨params⟩
    cases params with
    | direct h => tauto
    | adjusted h _ _ => tauto
  · intro h
    by_cases hd : q % 9 = 4 ∨ q % 9 = 7
    · exact ⟨.direct hd⟩
    · obtain ⟨ζ, hζ⟩ := exists_primitive_ninth_root K (by omega)
      exact ⟨.adjusted (by tauto) ζ hζ⟩

variable [DecidableEq K] [Fact (¬ IsSquare (-c))]

/-- Step 5, including the two scalar-multiplication branches in the adjusted profiles. -/
@[expose] def paperVerify (params : PaperParams K) (x z : E) : Option E :=
  match params with
  | .direct _ => checkCube x z
  | .adjusted _ ζ _ => verifyAndAdjustScalar ζ x z

private theorem paperVerify_sound (params : PaperParams K) {x z y : E}
    (h : paperVerify params x z = some y) : y ^ 3 = x := by
  cases params with
  | direct _ => exact checkCube_sound h
  | adjusted _ ζ _ =>
    rw [paperVerify, verifyAndAdjustScalar_eq] at h
    exact verifyAndAdjust_sound h

private theorem paperVerify_exact (params : PaperParams K) {x z : E} (h : z ^ 3 = x) :
    paperVerify params x z = some z := by
  cases params with
  | direct _ => simp [paperVerify, checkCube, h]
  | adjusted _ ζ _ => rw [paperVerify, verifyAndAdjustScalar_eq]; exact verifyAndAdjust_exact h

/-- Algorithm 1 written with plain field operations: the actual table-based axis and fused
roots, the paper's exponent, the binary adjacent-trace ladder, inversion-free recovery, and final
verification. No cube-root routine is supplied by the caller. It is the same algorithm as
`algorithm1` (the counted program's value; see `algorithm1With_eq_direct`) and is what the
correctness proof works with. -/
@[expose] def algorithm1Direct (params : PaperParams K) (x : E) : Option E :=
  if x.im = 0 then (paperBaseRoot params x.re).map ι
  else if x.re = 0 then (paperBaseRoot params (x.im / (-c))).bind fun a =>
    checkCube x (⟨0, a⟩ : E)
  else
    let n := x.norm
    let U := adjacentU x n
    (paperFused params U n).bind fun (m, ni, ui) =>
      paperVerify params x (fastRecover x ((q + 2) / 3) n m ni ui)

/-- Soundness and completeness on every input for every paper profile, including
both ninth-root adjustments. The only precomputed value in a high profile is `ζ`. -/
theorem algorithm1Direct_spec (params : PaperParams K) :
    RootSpec (algorithm1Direct (c := c) params) := by
  have hb := paperBaseRoot_spec params
  constructor
  · intro x z h
    by_cases hi : x.im = 0
    · have he : ι x.re = x := by ext <;> simp [hi]
      simp only [algorithm1Direct, ite_eq_left hi, Option.map_eq_some_iff] at h
      obtain ⟨r, hr, rfl⟩ := h
      rw [← map_pow, hb.sound hr, he]
    by_cases hr : x.re = 0
    · simp only [algorithm1Direct, ite_eq_right hi, ite_eq_left hr, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, hy⟩ := h
      exact checkCube_sound hy
    · simp only [algorithm1Direct, ite_eq_right hi, ite_eq_right hr, Option.bind_eq_some_iff] at h
      obtain ⟨⟨m, ni, ui⟩, _, hy⟩ := h
      exact paperVerify_sound params hy
  · intro x hc
    by_cases hi : x.im = 0
    · have he : ι x.re = x := by ext <;> simp [hi]
      obtain ⟨r, hr⟩ := hb.complete ((isCube_embed_iff (c := c) x.re).mp (he ▸ hc))
      exact ⟨ι r, by simp [algorithm1Direct, hi, hr]⟩
    by_cases hr : x.re = 0
    · obtain ⟨r, h⟩ := hb.complete ((imaginary_axis_iff x hr).mp hc)
      have he : (⟨0, r⟩ : E) = ι r * u := by ext <;> simp [QuadraticAlgebra.omega]
      have hz : (⟨0, r⟩ : E) ^ 3 = x := by
        rw [he, mul_pow, ← map_pow, hb.sound h, ← imaginary_factor x hr]
      exact ⟨⟨0, r⟩, by simp [algorithm1Direct, hi, hr, h, checkCube, hz]⟩
    have hx : x ≠ 0 := fun h => hr (h ▸ rfl)
    have hn := QuadraticAlgebra.norm_eq_zero_iff_eq_zero.not.mpr hx
    have ht := two_ne_zero_of_nonsquare (c := c)
    obtain ⟨m, hm, hm3⟩ := paperFused_complete params (adjacentU_ne_zero x ht hr hi) hn
      (((quadratic_cube_iff hx).mp hc).1)
    have hq := paperParams_nonempty_iff.mp (show Nonempty (PaperParams K) from ⟨params⟩)
    have hγ : ((x / star x) ^ ((q + 2) / 3)) ^ 3 = x / star x := by
      rw [← pow_mul, show (q + 2) / 3 * 3 = (q + 1) + 1 by omega, pow_succ,
        torusProjection_pow_card hx, one_mul]
    have hz := fastRecover_cube x _ ht hr hi hm3 hγ
    refine ⟨fastRecover x ((q + 2) / 3) x.norm m x.norm⁻¹ (adjacentU x x.norm)⁻¹, ?_⟩
    simp only [algorithm1Direct, ite_eq_right hi, ite_eq_right hr, hm]
    exact paperVerify_exact params hz

end Fp2Cbrt
