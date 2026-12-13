module

public import Fp2Cbrt.Obstruction
public import Fp2Cbrt.Reduction

public section

namespace Fp2Cbrt

/-- Use the torus inverse-exponent formula with group size `μ`. -/
def cofactorExponent (μ : ℕ) : ℕ := if μ = 1 then 1 else torusExponent (μ - 1)

theorem cofactorExponent_spec {μ : ℕ} (hc : Nat.Coprime 3 μ) :
    0 < cofactorExponent μ ∧ ∃ j : ℕ, 3 * cofactorExponent μ = 1 + j * μ := by
  have hn := Nat.prime_three.coprime_iff_not_dvd.mp hc
  have h : μ - 1 + 1 = μ := by omega
  by_cases hμ : μ = 1
  · subst μ; exact ⟨by decide, 2, by decide⟩
  have he := torusExponent_modEq (μ - 1) (by omega)
  rw [h, hc.gcd_eq_one, Nat.div_one] at he
  simp only [cofactorExponent, hμ, ↓reduceIte]
  have hp : 0 < torusExponent (μ - 1) := by
    by_contra! hz
    have he' := he.dvd'
    exact hμ (Nat.eq_one_of_dvd_one (by simpa [show torusExponent (μ - 1) = 0 by omega] using he'))
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega)).mp he.symm
  exact ⟨hp, j, by simpa [Nat.mul_comm μ] using hj⟩

variable {K : Type*} [Field K] [Fintype K] {c : K} [Fact (¬ IsSquare (-c))]
local notation "E" => QuadraticAlgebra K (-c) 0

/-- A generator of the required order exists among the norm-one field elements. -/
theorem sylowGenerator_exists {v μ : ℕ}
    (hq : Fintype.card K + 1 = 3 ^ v * μ) :
    ∃ g : E, g.norm = 1 ∧ orderOf g = 3 ^ v := by
  classical
  let _ : Fintype E := Fintype.ofEquiv (K × K) (QuadraticAlgebra.equivProd (-c) 0).symm
  obtain ⟨g, hg⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Eˣ)).mp inferInstance
  have hcard : Fintype.card E = Fintype.card K ^ 2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd (-c) 0), Fintype.card_prod, sq]
  have hd : 3 ^ v ∣ orderOf g := by
    rw [hg, Nat.card_eq_fintype_card, Fintype.card_units, hcard,
      show 1 = (1 : ℕ) ^ 2 by decide, Nat.sq_sub_sq]
    exact dvd_mul_of_dvd_left ⟨μ, hq⟩ _
  let u := g ^ (orderOf g / 3 ^ v)
  have hu : orderOf (u : E) = 3 ^ v := orderOf_units.trans
    (orderOf_pow_orderOf_div (orderOf_pos g).ne' hd)
  refine ⟨u, ?_, hu⟩
  apply (algebraMap K E).injective
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star, star_eq_pow_card, mul_comm, ← pow_succ,
    hq, ← hu, pow_mul, pow_orderOf_eq_one, one_pow, map_one]

/-- Cubeness removes one factor of three from the period of the residual. -/
theorem sylowResidual_pow_one {v μ : ℕ}
    (hq : Fintype.card K + 1 = 3 ^ v * μ) (hcop : Nat.Coprime 3 μ)
    {x : E} (hx : x ≠ 0) (hc : IsCube x) :
    let α := x / star x
    ((α ^ cofactorExponent μ) ^ 3 / α) ^ (3 ^ (v - 1)) = 1 := by
  let α := x / star x
  change ((α ^ cofactorExponent μ) ^ 3 / α) ^ (3 ^ (v - 1)) = 1
  have ha : α ≠ 0 := div_ne_zero hx (star_ne_zero.mpr hx)
  have hp : α ^ (μ * 3 ^ (v - 1)) = 1 := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simpa [α, hq] using torusProjection_pow_card hx
    obtain ⟨y, rfl⟩ := hc
    have hy : y ≠ 0 := by rintro rfl; simp at hx
    dsimp only [α]
    rw [star_pow, ← div_pow, ← pow_mul]
    convert torusProjection_pow_card hy using 2
    rw [hq, show 3 ^ v = 3 ^ (v - 1) * 3 by rw [← pow_succ]; congr 1; omega]
    ac_rfl
  obtain ⟨j, hj⟩ := (cofactorExponent_spec hcop).2
  rw [← pow_mul, Nat.mul_comm _ 3, hj, pow_add, pow_one,
    mul_comm α, mul_div_cancel_right₀ _ ha, ← pow_mul,
    Nat.mul_assoc, pow_mul', hp, one_pow]

end Fp2Cbrt
