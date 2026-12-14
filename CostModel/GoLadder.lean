import CostModel.Phases
import CostModel.Bls377

/-!
# The Go ladder is the same ladder

The model counts the recursive ladder `lucasK`, which mirrors `Fp2Cbrt.lucasPair`. The Go
reference implementation runs the same binary ladder as a loop (`lucasV2` in
`fp2/*/cbrt.go`): it starts from the pair for the top bit, `(α, α² − 2)`, walks the bits
`lb, lb − 1, …, 1` of the exponent, and handles bit 0 at the end assuming it is 1.

`lucasGoK` transcribes that loop, including how Go reads a bit out of 64-bit limbs.
`lucasGoK_eq_lucasK` shows that, for every odd exponent `e` and loop bound
`lb = ⌊log₂ e⌋ − 1`, the loop returns exactly what the recursive ladder returns and performs
exactly the same operations. `bls377_lucasGo` instantiates it with the constants hard-coded in
the Go code for BLS12-377.
-/

namespace CostModel

open Fp2Cbrt

variable {K : Type*} [Field K] [DecidableEq K]

/-- Two counted computations are equal when they return the same value at the same cost. -/
theorem Counted.eq_of {α : Type*} {x y : Counted α} (hv : x.val = y.val) (hc : x.cost = y.cost) :
    x = y := by
  cases x; cases y; simp_all

-- ANCHOR: goLadderDefs
/-- One iteration of the Go loop on bit `b`: `prod = v0·v1 − α`, then either
`(v0, v1) := (v0² − 2, prod)` (bit 0) or `(v0, v1) := (prod, v1² − 2)` (bit 1). -/
def goStepK (τ : K) (b : Bool) (v : K × K) : Counted (K × K) := do
  let p ← mulK v.1 v.2
  let u ← subK p τ
  if b then do
    let s ← sqrK v.2
    let r ← subK s 2
    pure (u, r)
  else do
    let s ← sqrK v.1
    let r ← subK s 2
    pure (r, u)

/-- The loop `for i := n; i >= 1; i--`, reading bit `i` with `bit`. -/
def goLoopK (τ : K) (bit : ℕ → Bool) : ℕ → K × K → Counted (K × K)
  | 0, v => pure v
  | n + 1, v => do
    let v' ← goStepK τ (bit (n + 1)) v
    goLoopK τ bit n v'

/-- Go's `lucasV2` with loop bound `lb` and bit reader `bit`: initialise with the top bit,
run the loop over bits `lb … 1`, then the final step for bit 0 = 1. -/
def lucasGoK (τ : K) (bit : ℕ → Bool) (lb : ℕ) : Counted (K × K) := do
  let s ← sqrK τ
  let v1 ← subK s 2
  let v ← goLoopK τ bit lb (τ, v1)
  let p ← mulK v.1 v.2
  let te ← subK p τ
  let s ← sqrK v.2
  let te1 ← subK s 2
  pure (te, te1)
-- ANCHOR_END: goLadderDefs

-- ANCHOR: goLadderProof
omit [DecidableEq K] in
/-- One loop iteration is one step of the recursive ladder: on the pair for `⌊k/2⌋` and the
last bit of `k`, it produces the pair for `k`. -/
theorem goStepK_spec (τ : K) {k : ℕ} (hk : 2 ≤ k) :
    (goStepK τ (k % 2 = 1) (lucasPair τ (k / 2))).val = lucasPair τ k ∧
      (goStepK τ (k % 2 = 1) (lucasPair τ (k / 2))).cost = ⟨1, 1, 0, 2, 0, 0⟩ := by
  constructor
  · conv_rhs => rw [lucasPair]
    simp only [show ¬ (k = 0) by omega, show ¬ (k = 1) by omega, ↓reduceIte]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;>
      simp [goStepK, h, mulK, subK, sqrK]
  · by_cases h : k % 2 = 1 <;> simp [goStepK, h, mulK, subK, sqrK]

omit [DecidableEq K] in
/-- Loop invariant: after the iterations for bits `n, …, 1`, starting from the pair for
`⌊e / 2^(n+1)⌋`, the state is the pair for `⌊e/2⌋`; each iteration costs `1M 1S 2A`. -/
theorem goLoopK_spec (τ : K) (e : ℕ) :
    ∀ n : ℕ, 1 ≤ e / 2 ^ (n + 1) →
      (goLoopK τ (fun i => e.testBit i) n (lucasPair τ (e / 2 ^ (n + 1)))).val =
          lucasPair τ (e / 2) ∧
        (goLoopK τ (fun i => e.testBit i) n (lucasPair τ (e / 2 ^ (n + 1)))).cost =
          ⟨n, n, 0, 2 * n, 0, 0⟩ := by
  intro n
  induction n with
  | zero => intro _; simp [goLoopK]
  | succ n ih =>
    intro hpos
    set k := e / 2 ^ (n + 1) with hk
    have hhalf : k / 2 = e / 2 ^ (n + 2) := by
      rw [hk, Nat.div_div_eq_div_mul, ← pow_succ]
    have hk2 : 2 ≤ k := by
      have : 1 ≤ k / 2 := hhalf ▸ hpos
      omega
    have hbit : e.testBit (n + 1) = decide (k % 2 = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hk]
    have hstep := goStepK_spec τ hk2
    rw [hhalf] at hstep
    obtain ⟨ihv, ihc⟩ := ih (by omega)
    simp only [goLoopK, Counted.bind_val, Counted.bind_cost, hbit, hstep.1, hstep.2, ihv, ihc]
    refine ⟨by simp, ?_⟩
    ext <;> simp <;> omega

/-- *The Go loop is the recursive ladder.* For every odd exponent `e` and the loop bound
`lb` with `lb + 1 = ⌊log₂ e⌋` (so `e ≥ 3`), Go's `lucasV2`, reading the bits of `e`, returns
exactly the pair `(V_e(τ), V_{e+1}(τ))` that the recursive ladder returns, and performs exactly
the same operations: `⌊log₂ e⌋` multiplications, `⌊log₂ e⌋ + 1` squarings and
`2⌊log₂ e⌋ + 1` additions. -/
theorem lucasGoK_eq_lucasK (τ : K) {e lb : ℕ} (hodd : e % 2 = 1) (hlb : lb + 1 = Nat.log 2 e) :
    lucasGoK τ (fun i => e.testBit i) lb = lucasK τ e := by
  have he : e ≠ 0 := by omega
  have htop : e / 2 ^ (lb + 1) = 1 := by
    rw [hlb]
    have h1 := Nat.pow_log_le_self 2 he
    have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) e
    rw [pow_succ] at h2
    exact Nat.div_eq_of_lt_le (by simpa using h1) (by linarith)
  have h3 : 3 ≤ e := by
    have : 1 ≤ Nat.log 2 e := by omega
    have := Nat.pow_le_of_le_log he this
    omega
  obtain ⟨hv, hc⟩ := lucasK_spec τ e
  have hinit : ((τ, τ ^ 2 - 2) : K × K) = lucasPair τ (e / 2 ^ (lb + 1)) := by
    rw [htop, lucasPair]; simp
  obtain ⟨lv, lc⟩ := goLoopK_spec τ e lb (by omega)
  rw [← hinit] at lv lc
  have hfinal := goStepK_spec τ (k := e) (by omega)
  simp only [hodd, decide_true] at hfinal
  -- assemble value and cost
  have hval : (lucasGoK τ (fun i => e.testBit i) lb).val = lucasPair τ e := by
    rw [← hfinal.1]
    simp [lucasGoK, goStepK, lv, mulK, subK, sqrK]
  have hcost : (lucasGoK τ (fun i => e.testBit i) lb).cost =
      ⟨Nat.log 2 e, Nat.log 2 e + 1, 0, 2 * Nat.log 2 e + 1, 0, 0⟩ := by
    simp only [lucasGoK, Counted.bind_cost, sqrK_cost, subK_cost, mulK_cost,
      sqrK_val, subK_val, lc, Counted.pure_cost]
    ext <;> simp <;> omega
  exact Counted.eq_of (hval.trans hv.symm) (hcost.trans (hc he).symm)
-- ANCHOR_END: goLadderProof

/-! ## The constants in the Go code for BLS12-377 -/

-- ANCHOR: goLadderBls377
/-- Go reads bit `i` of a little-endian array of 64-bit limbs as
`(limbs[i/64] >> (i%64)) & 1`. -/
def goBit (limbs : List ℕ) (i : ℕ) : Bool :=
  (limbs.getD (i / 64) 0 >>> (i % 64)) &&& 1 == 1

/-- The number a little-endian list of 64-bit limbs stands for. -/
def limbsValue : List ℕ → ℕ
  | [] => 0
  | l :: ls => l + 2 ^ 64 * limbsValue ls

/-- `lucasExponent` as hard-coded in `fp2/pp377/cbrt.go` (six little-endian 64-bit limbs). -/
def bls377LucasLimbs : List ℕ :=
  [3195374304363544577, 553507811686875136, 13041240781673928704,
    12925598459776577839, 17059168371523044115, 40366104235498232]

/-- The loop bound hard-coded in `fp2/pp377/cbrt.go` (`for i := 374; i >= 1; i--`). -/
def bls377LoopBound : ℕ := 374

theorem bls377LucasLimbs_value : limbsValue bls377LucasLimbs = (bls377P + 2) / 3 := by
  decide +kernel

/-- Go's limb-based bit read agrees with the bits of `(p + 2)/3` at every position the loop
reads. -/
theorem bls377_goBit : ∀ i < bls377LoopBound + 1,
    goBit bls377LucasLimbs i = ((bls377P + 2) / 3).testBit i := by
  decide +kernel

/-- *The Go ladder for BLS12-377 is the model's ladder.* With the exponent limbs and loop
bound hard-coded in the Go code, `lucasV2` returns exactly `(V_e(τ), V_{e+1}(τ))` for
`e = (p + 2)/3` and performs exactly the model's operations: 375 M, 376 S, 751 A. -/
theorem bls377_lucasGo (τ : K) :
    lucasGoK τ (goBit bls377LucasLimbs) bls377LoopBound = lucasK τ ((bls377P + 2) / 3) := by
  have hodd : ((bls377P + 2) / 3) % 2 = 1 := by decide +kernel
  have hlb : bls377LoopBound + 1 = Nat.log 2 ((bls377P + 2) / 3) := by
    rw [bls377_ladderL]; rfl
  rw [← lucasGoK_eq_lucasK τ hodd hlb]
  -- the loop only reads bits `lb, …, 1`, where Go's reader and `testBit` agree
  have hloop : ∀ n ≤ bls377LoopBound, ∀ v : K × K,
      goLoopK τ (goBit bls377LucasLimbs) n v =
        goLoopK τ (fun i => ((bls377P + 2) / 3).testBit i) n v := by
    intro n
    induction n with
    | zero => intro _ v; rfl
    | succ n ih =>
      intro hn v
      simp only [goLoopK, bls377_goBit (n + 1) (by omega)]
      congr 1
      funext v'
      exact ih (by omega) v'
  simp only [lucasGoK, hloop bls377LoopBound le_rfl]
-- ANCHOR_END: goLadderBls377

end CostModel
