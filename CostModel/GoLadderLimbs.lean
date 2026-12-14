import CostModel.GoLadder

/-!
# The Go ladder with hard-coded limbs, for any prime

`bls377_lucasGo` (in `GoLadder.lean`) shows, for BLS12-377, that Go's `lucasV2` with the
hard-coded `lucasExponent` limbs and loop bound is the model's ladder. The argument only uses
three facts about the constants, which `lucasGoK_limbs_eq_lucasK` takes as hypotheses; each
prime then checks them by kernel computation.
-/

namespace CostModel

open Fp2Cbrt

variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- The loop only reads bits `n, …, 1`, so two bit readers that agree there give the same
loop. -/
theorem goLoopK_congr (τ : K) {bit bit' : ℕ → Bool} :
    ∀ n, (∀ i, 1 ≤ i → i ≤ n → bit i = bit' i) → ∀ v : K × K,
      goLoopK τ bit n v = goLoopK τ bit' n v := by
  intro n
  induction n with
  | zero => intro _ v; rfl
  | succ n ih =>
    intro hb v
    simp only [goLoopK, hb (n + 1) (by omega) le_rfl]
    congr 1
    funext v'
    exact ih (fun i h1 h2 => hb i h1 (by omega)) v'

/-- *Go's ladder with hard-coded constants is the model's ladder.* If the limbs encode `e`,
`e` is odd, the loop bound satisfies `lb + 1 = ⌊log₂ e⌋`, and Go's limb-based bit read agrees
with the bits of `e` at positions `0, …, lb`, then `lucasV2` returns exactly
`(V_e(τ), V_{e+1}(τ))` and performs exactly the model's operations. -/
theorem lucasGoK_limbs_eq_lucasK (τ : K) (limbs : List ℕ) (lb e : ℕ)
    (_hval : limbsValue limbs = e) (hodd : e % 2 = 1) (hlb : lb + 1 = Nat.log 2 e)
    (hbit : ∀ i < lb + 1, goBit limbs i = e.testBit i) :
    lucasGoK τ (goBit limbs) lb = lucasK τ e := by
  rw [← lucasGoK_eq_lucasK τ hodd hlb]
  simp only [lucasGoK,
    goLoopK_congr τ lb (fun i _ h2 => hbit i (by omega))]

end CostModel
