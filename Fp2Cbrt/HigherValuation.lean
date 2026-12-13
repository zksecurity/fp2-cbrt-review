module

public import Fp2Cbrt.SylowLoop
public import Fp2Cbrt.SylowSetup
public import Fp2Cbrt.Algorithm
public import Fp2Cbrt.BaseField

public section

namespace Fp2Cbrt

variable {K : Type*} [Field K] [Fintype K] {c : K}
local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K
local notation "ι" => algebraMap K E

/-- Section 6.3's field parameters. Only `v`, `μ` and the torus generator `g` are data. -/
structure SylowParams (K : Type*) [Field K] [Fintype K] (c : K) where
  /-- The 3-adic valuation of `q + 1`. -/
  v : ℕ
  /-- The cofactor of `q + 1` prime to 3. -/
  μ : ℕ
  hv : 2 ≤ v
  size_eq : Fintype.card K + 1 = 3 ^ v * μ
  coprime : Nat.Coprime 3 μ
  /-- A norm-one element of order exactly `3 ^ v`: the generator Algorithm 2 searches in. -/
  g : QuadraticAlgebra K (-c) 0
  norm_one : g.norm = 1
  order_eq : orderOf g = 3 ^ v

/-- Precomputation is possible for any factorization in the stated range. -/
theorem sylowParams_exist [Fact (¬ IsSquare (-c))] {v μ : ℕ} (hv : 2 ≤ v)
    (hsize : q + 1 = 3 ^ v * μ) (hcop : Nat.Coprime 3 μ) :
    ∃ p : SylowParams K c, p.v = v ∧ p.μ = μ := by
  obtain ⟨g, hn, hg⟩ := sylowGenerator_exists (c := c) hsize
  exact ⟨⟨v, μ, hv, hsize, hcop, g, hn, hg⟩, rfl, rfl⟩

variable [DecidableEq K] [Fact (¬ IsSquare (-c))]

/-- Algorithm 2 with the paper's input invariant. The output is a root *in the torus*,
not just an extension-field root. `t ^ (3 ^ (v-1)) = 1` expresses the residual order bound. -/
theorem algorithm2_spec (p : SylowParams K c) {α γ t : E} (hunit : γ.norm = 1)
    (ht : t ^ (3 ^ (p.v - 1)) = 1) (hγ : γ ^ 3 = α * t) :
    ∃ y, sylowCorrect p.v p.g γ t = some y ∧ y.norm = 1 ∧ y ^ 3 = α := by
  obtain ⟨y, hy, he⟩ := sylowCorrect_complete (by have := p.hv; omega) p.order_eq ht hγ
  exact ⟨y, hy, QuadraticAlgebra.norm_eq_one (sylowCorrect_mem (unitary E)
    (QuadraticAlgebra.mem_unitary p.norm_one) (QuadraticAlgebra.mem_unitary hunit) hy), he⟩

/-- The full-element route in §6.3. Initialize the error from the actual torus power;
keep both coordinates during correction (the trace alone loses the sign). -/
@[expose] def sylowCbrt (p : SylowParams K c) (x : E) : Option E :=
  if x = 0 then some 0 else
    let α := x / star x
    let γ := α ^ cofactorExponent p.μ
    let η := γ ^ 3 / α
    let m := baseCandidate x.norm
    (sylowCorrect p.v p.g γ η).bind fun y => checkCube x (x * star y / ι m)

/-- The higher-valuation algorithm returns exactly on cubes, including zero, without
an assumed root oracle. Soundness also covers inputs outside the loop's valid error bound. -/
theorem sylowCbrt_spec (p : SylowParams K c) : RootSpec (sylowCbrt p) := by
  constructor
  · intro x z h
    by_cases hx : x = 0
    · subst x
      have hz : z = 0 := by simpa [sylowCbrt] using h.symm
      simp [hz]
    · simp only [sylowCbrt, ite_eq_right hx, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, hcheck⟩ := h
      exact checkCube_sound hcheck
  · intro x hc
    by_cases hx : x = 0
    · exact ⟨0, by simp [sylowCbrt, hx]⟩
    let α := x / star x
    let γ := α ^ cofactorExponent p.μ
    let η := γ ^ 3 / α
    have hα : α ≠ 0 := div_ne_zero hx (star_ne_zero.mpr hx)
    have hη : η ^ (3 ^ (p.v - 1)) = 1 := sylowResidual_pow_one p.size_eq p.coprime hx hc
    have hγ : γ ^ 3 = α * η := by dsimp only [η]; field_simp
    obtain ⟨y, hy, hy3⟩ := sylowCorrect_complete (by have := p.hv; omega) p.order_eq hη hγ
    have hq : q % 3 = 2 := by
      have ht : 3 ∣ 3 ^ p.v := dvd_pow_self 3 (by have := p.hv; omega)
      have hd : 3 ∣ q + 1 := p.size_eq ▸ dvd_mul_of_dvd_left ht p.μ
      omega
    have hm := (baseCandidate_unique hq x.norm (baseCandidate x.norm)).2 rfl
    have hz := recover_quadratic hx hm hy3
    refine ⟨x * star y / ι (baseCandidate x.norm), ?_⟩
    simp only [sylowCbrt, ite_eq_right hx]
    change (sylowCorrect p.v p.g γ η).bind _ = _
    rw [hy]
    exact (show checkCube x (x * star y / ι (baseCandidate x.norm)) = some _ by
      rw [checkCube, ite_eq_left hz])

end Fp2Cbrt
