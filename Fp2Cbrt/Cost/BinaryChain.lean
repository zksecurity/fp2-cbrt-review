module

public import Fp2Cbrt.Cost.Chain

/-!
# Left-to-right square-and-multiply as a chain

For i-p765 the Go helper `ExpByCbrtHelperQMinus4Div9` is not an addition chain: it calls
gnark's generic `Element.Exp` (`fp/ip765/element.go`), which runs

```go
z.Set(&x)
for i := e.BitLen() - 2; i >= 0; i-- {
    z.Square(z)
    if e.Bit(i) == 1 {
        z.Mul(z, &x)
    }
}
```

`binaryChain h` is that loop written as a `Chain`: register `0` is `x`; each iteration squares
the last register and, if bit `i` of `h` is set, multiplies the last register by register `0`.
Since `e.BitLen() - 1 = ⌊log₂ h⌋`, the loop runs over the bits `⌊log₂ h⌋ − 1, …, 0`.

For every `h ≥ 1` it computes `x^h` with `⌊log₂ h⌋` squarings and (number of 1 bits of h) − 1
multiplications (`binaryChain_exponent`, `binaryChain_sqrs`, `binaryChain_muls`).

`powChain h` is the fallback for `Fp2Cbrt.algorithm1`: `binaryChain h`, except for `h = 0`.
-/

@[expose] public section

namespace CostModel

/-- The iterations of the loop for bits `n − 1, …, 0` of `h`, when `k` registers are already
present (so the last one, `z`, is register `k − 1`). -/
def binaryLoop (h : ℕ) : ℕ → ℕ → Chain
  | 0, _ => []
  | n + 1, k =>
    if h.testBit n then .sqr (k - 1) :: .mul k 0 :: binaryLoop h n (k + 2)
    else .sqr (k - 1) :: binaryLoop h n (k + 1)

/-- gnark's `Exp(x, h)` as a chain: start with `z = x` (one register), then run the loop over
bits `⌊log₂ h⌋ − 1, …, 0`. -/
def binaryChain (h : ℕ) : Chain := binaryLoop h (Nat.log 2 h) 1

/-- Number of 1 bits of `h` among positions `0, …, n − 1`. -/
def onesBelow (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => onesBelow h n + if h.testBit n then 1 else 0

/-- Number of 1 bits of `h` (all bits above position `⌊log₂ h⌋` are zero). -/
def bitCount (h : ℕ) : ℕ := onesBelow h (Nat.log 2 h + 1)

theorem binaryLoop_sqrs (h : ℕ) : ∀ n k, (binaryLoop h n k).sqrs = n := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    simp only [binaryLoop]
    split_ifs <;> simp [Chain.sqrs, ih]

theorem binaryLoop_muls (h : ℕ) : ∀ n k, (binaryLoop h n k).muls = onesBelow h n := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    simp only [binaryLoop, onesBelow]
    split_ifs <;> simp [Chain.muls, ih]

/-- Loop invariant on exponents: if the registers hold exponents `es` with `es[0] = 1` and last
entry `a`, then after the iterations for bits `n − 1, …, 0` the last register holds
`a · 2^n + (h mod 2^n)`. -/
theorem binaryLoop_exps (h : ℕ) : ∀ n (es : List ℕ) (a : ℕ), es ≠ [] → es.getD 0 0 = 1 →
    es.getLast? = some a →
    (Chain.expsFrom (binaryLoop h n es.length) es).getLast? = some (a * 2 ^ n + h % 2 ^ n) := by
  intro n
  induction n with
  | zero => intro es a _ _ ha; simpa [binaryLoop, Chain.expsFrom, Nat.mod_one] using ha
  | succ n ih =>
    intro es a hne h0 ha
    have hlen : 1 ≤ es.length := List.length_pos_iff.mpr hne
    have hlast : es.getD (es.length - 1) 0 = a := by
      rw [List.getLast?_eq_getElem?] at ha
      simp [List.getD_eq_getElem?_getD, ha]
    have hmod : h % 2 ^ (n + 1) = h % 2 ^ n + 2 ^ n * (h / 2 ^ n % 2) := by
      rw [pow_succ, Nat.mod_mul]
    have hbit : h / 2 ^ n % 2 = if h.testBit n then 1 else 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rcases Nat.mod_two_eq_zero_or_one (h / 2 ^ n) with hb | hb <;> simp [hb]
    -- appending a register keeps `es[0] = 1`
    have happ (l : List ℕ) (x : ℕ) (hl : l ≠ []) (hl0 : l.getD 0 0 = 1) :
        (l ++ [x]).getD 0 0 = 1 := by
      obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hl
      simpa using hl0
    simp only [binaryLoop]
    split_ifs with hb
    · -- bit 1: square, then multiply by `x`
      set es1 := es ++ [a + a] with hes1
      set es2 := es1 ++ [(a + a) + 1] with hes2
      have hs1 : Step.exp es (.sqr (es.length - 1)) = a + a := by rw [Step.exp, hlast]
      have hs2 : Step.exp es1 (.mul es.length 0) = (a + a) + 1 := by
        simp only [Step.exp, hes1]
        rw [show (es ++ [a + a]).getD es.length 0 = a + a by simp [List.getD_eq_getElem?_getD]]
        rw [happ es _ hne h0]
      have hl2 : es2.length = es.length + 2 := by simp [hes2, hes1]
      simp only [Chain.expsFrom, hs1, ← hes1, hs2, ← hes2]
      rw [← hl2, ih es2 (a + a + 1) (by simp [hes2]) (happ _ _ (by simp [hes1])
        (happ _ _ hne h0)) (by simp [hes2])]
      rw [hmod, hbit]; simp only [hb, ↓reduceIte]
      congr 1; ring
    · -- bit 0: square only
      set es1 := es ++ [a + a] with hes1
      have hs1 : Step.exp es (.sqr (es.length - 1)) = a + a := by rw [Step.exp, hlast]
      have hl1 : es1.length = es.length + 1 := by simp [hes1]
      simp only [Chain.expsFrom, hs1, ← hes1]
      rw [← hl1, ih es1 (a + a) (by simp [hes1]) (happ _ _ hne h0) (by simp [hes1])]
      rw [hmod, hbit]; simp only [hb, Bool.false_eq_true, ↓reduceIte]
      congr 1; ring

theorem div_two_pow_log (h : ℕ) (hh : h ≠ 0) : h / 2 ^ Nat.log 2 h = 1 := by
  have h1 := Nat.pow_log_le_self 2 hh
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) h
  rw [pow_succ] at h2
  exact Nat.div_eq_of_lt_le (by simpa using h1) (by linarith)

/-- The top bit of `h ≥ 1` is set. -/
theorem testBit_log_two (h : ℕ) (hh : h ≠ 0) : h.testBit (Nat.log 2 h) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, div_two_pow_log h hh]; rfl

/-- `binaryChain h` computes `x ^ h`. -/
theorem binaryChain_exponent (h : ℕ) (hh : 1 ≤ h) : (binaryChain h).exponent = h := by
  have := binaryLoop_exps h (Nat.log 2 h) [1] 1 (by simp) rfl rfl
  simp only [List.length_singleton] at this
  rw [binaryChain, Chain.exponent, this, Option.getD_some, one_mul]
  have hd := Nat.div_add_mod h (2 ^ Nat.log 2 h)
  rw [div_two_pow_log h (by omega), mul_one] at hd
  exact hd

/-- `S_h = ⌊log₂ h⌋`. -/
theorem binaryChain_sqrs (h : ℕ) : (binaryChain h).sqrs = Nat.log 2 h :=
  binaryLoop_sqrs h _ _

/-- `M_h` = (number of 1 bits of `h`) − 1. -/
theorem binaryChain_muls (h : ℕ) (hh : 1 ≤ h) : (binaryChain h).muls = bitCount h - 1 := by
  rw [binaryChain, binaryLoop_muls, bitCount, onesBelow, testBit_log_two h (by omega)]
  simp

/-- The fallback chain `algorithm1` uses for `w^h`: `binaryChain h` for `h ≥ 1`. For `h = 0` (fields of
size 4, 7 or 19) `binaryChain 0` is the empty chain, which computes `w¹`, so the one-step chain
`[.sqr 1]` is used instead: it squares the out-of-range register `1`, read as `1`. -/
def powChain (h : ℕ) : Chain := if h = 0 then [.sqr 1] else binaryChain h

/-- `powChain h` computes `x ^ h`, for every `h`. -/
theorem powChain_exponent (h : ℕ) : (powChain h).exponent = h := by
  unfold powChain
  split_ifs with hh
  · subst hh; rfl
  · exact binaryChain_exponent h (by omega)

end CostModel
