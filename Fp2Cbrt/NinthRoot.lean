module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Fp2Cbrt

/-- The adjusted branch can choose its ninth root once, from a generator of the units. -/
theorem exists_primitive_ninth_root (K : Type*) [Field K] [Fintype K]
    (h : 9 ∣ Fintype.card K - 1) : ∃ ζ : K, IsPrimitiveRoot ζ 9 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hpos : 0 < orderOf g := orderOf_pos g
  rw [Nat.card_units, Nat.card_eq_fintype_card] at hg
  obtain ⟨d, hd⟩ := h
  refine ⟨↑(g ^ d), IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  exact IsPrimitiveRoot.pow hpos (IsPrimitiveRoot.orderOf g) ((hg.trans hd).trans (Nat.mul_comm 9 d))

/-- With the paper's convention that the primitive cube root of unity is `ζ⁶` (the paper's `ω`, not
`QuadraticAlgebra.omega`), the two cube corrections are `(ζ⁶)²` and `ζ⁶`. -/
theorem ninth_root_convention {K : Type*} [CommMonoid K] {ζ : K} (hζ : IsPrimitiveRoot ζ 9) :
    IsPrimitiveRoot (ζ ^ 6) 3 ∧ ζ ^ 3 = (ζ ^ 6) ^ 2 ∧ (ζ ^ 2) ^ 3 = ζ ^ 6 := by
  have h3 : IsPrimitiveRoot (ζ ^ 3) 3 := IsPrimitiveRoot.pow (by decide) hζ rfl
  refine ⟨?_, ?_, (pow_mul ζ 2 3).symm⟩
  · rw [show 6 = 3 * 2 by decide, pow_mul]
    exact h3.pow_of_coprime 2 (by decide)
  · rw [← pow_mul, show 6 * 2 = 9 + 3 by decide, pow_add, hζ.pow_eq_one, one_mul]

end Fp2Cbrt
