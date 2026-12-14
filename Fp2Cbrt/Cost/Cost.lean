module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# Operation counts and the counting monad

The paper (ePrint 2026/392, §4) counts six operation classes. `Cost` records one counter
per class, and `Counted α` is a computation returning an `α` together with the operations
it performed. Primitive operations (`mulK`, `sqrK`, ...) return the ordinary field result
and tick exactly one counter.
-/

@[expose] public section

universe u

namespace CostModel

/-- One counter per operation class of the paper:
`M_p`, `S_p`, `C_p` (multiplication by an input-independent constant), `A_p`
(addition, subtraction, doubling), `M_{p²}` and `S_{p²}`. Negations, assignments and
equality tests are free and have no counter. -/
@[ext] structure Cost where
  /-- `M_p`: general multiplications in the base field. -/
  mul : ℕ
  /-- `S_p`: squarings in the base field. -/
  sqr : ℕ
  /-- `C_p`: multiplications by an input-independent constant. -/
  cmul : ℕ
  /-- `A_p`: additions, subtractions and doublings. -/
  add : ℕ
  /-- `M_{p²}`: multiplications in the quadratic extension. -/
  mul2 : ℕ
  /-- `S_{p²}`: squarings in the quadratic extension. -/
  sqr2 : ℕ
  deriving DecidableEq, Repr

namespace Cost

instance : Zero Cost := ⟨⟨0, 0, 0, 0, 0, 0⟩⟩

instance : Add Cost :=
  ⟨fun a b => ⟨a.mul + b.mul, a.sqr + b.sqr, a.cmul + b.cmul, a.add + b.add,
    a.mul2 + b.mul2, a.sqr2 + b.sqr2⟩⟩

@[simp] theorem zero_def : (0 : Cost) = ⟨0, 0, 0, 0, 0, 0⟩ := rfl

@[simp] theorem mk_add_mk (a b c d e f a' b' c' d' e' f' : ℕ) :
    (⟨a, b, c, d, e, f⟩ + ⟨a', b', c', d', e', f'⟩ : Cost) =
      ⟨a + a', b + b', c + c', d + d', e + e', f + f'⟩ := rfl

@[simp] theorem add_mul' (x y : Cost) : (x + y).mul = x.mul + y.mul := rfl
@[simp] theorem add_sqr (x y : Cost) : (x + y).sqr = x.sqr + y.sqr := rfl
@[simp] theorem add_cmul (x y : Cost) : (x + y).cmul = x.cmul + y.cmul := rfl
@[simp] theorem add_add (x y : Cost) : (x + y).add = x.add + y.add := rfl
@[simp] theorem add_mul2 (x y : Cost) : (x + y).mul2 = x.mul2 + y.mul2 := rfl
@[simp] theorem add_sqr2 (x y : Cost) : (x + y).sqr2 = x.sqr2 + y.sqr2 := rfl

instance : AddCommMonoid Cost where
  add_assoc a b c := by ext <;> simp [Nat.add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp [Nat.add_comm]
  nsmul := nsmulRec

/-- The paper's weighted cost `W = #M_p + 0.8·#S_p + 3·#M_{p²} + 2·#S_{p²}`.
Constant multiplications and additions are not weighted. -/
def weight (x : Cost) : ℚ := x.mul + 4 / 5 * x.sqr + 3 * x.mul2 + 2 * x.sqr2

end Cost

/-- A computation that returns a value and the operations it performed.
-- CHOICE: a writer monad (value, accumulated cost) rather than `StateM Cost`; running the
-- `StateM` version from the zero counter gives the same pair, and the writer form makes
-- `val` and `cost` plain projections. -/
structure Counted (α : Type u) where
  /-- The ordinary result of the computation. -/
  val : α
  /-- The operations performed to compute it. -/
  cost : Cost

namespace Counted

instance : Monad Counted where
  pure a := ⟨a, 0⟩
  bind x f := ⟨(f x.val).val, x.cost + (f x.val).cost⟩

@[simp] theorem pure_val {α : Type u} (a : α) : (pure a : Counted α).val = a := rfl
@[simp] theorem pure_cost {α : Type u} (a : α) : (pure a : Counted α).cost = 0 := rfl
@[simp] theorem bind_val {α β : Type u} (x : Counted α) (f : α → Counted β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] theorem bind_cost {α β : Type u} (x : Counted α) (f : α → Counted β) :
    (x >>= f).cost = x.cost + (f x.val).cost := rfl

/-- Perform no computation but record a cost. -/
def tick (c : Cost) : Counted Unit := ⟨(), c⟩

end Counted

section Primitives

variable {K : Type*} [Field K]

/-- `M_p`: a general base-field multiplication. -/
def mulK (x y : K) : Counted K := ⟨x * y, ⟨1, 0, 0, 0, 0, 0⟩⟩
/-- `S_p`: a base-field squaring. -/
def sqrK (x : K) : Counted K := ⟨x ^ 2, ⟨0, 1, 0, 0, 0, 0⟩⟩
/-- `C_p`: multiplication of `x` by an input-independent constant `k`. -/
def cmulK (x k : K) : Counted K := ⟨x * k, ⟨0, 0, 1, 0, 0, 0⟩⟩
/-- `A_p`: a base-field addition. -/
def addK (x y : K) : Counted K := ⟨x + y, ⟨0, 0, 0, 1, 0, 0⟩⟩
/-- `A_p`: a base-field subtraction. -/
def subK (x y : K) : Counted K := ⟨x - y, ⟨0, 0, 0, 1, 0, 0⟩⟩
/-- `A_p`: a doubling `2·x`. -/
def dblK (x : K) : Counted K := ⟨2 * x, ⟨0, 0, 0, 1, 0, 0⟩⟩

@[simp] theorem mulK_val (x y : K) : (mulK x y).val = x * y := rfl
@[simp] theorem mulK_cost (x y : K) : (mulK x y).cost = ⟨1, 0, 0, 0, 0, 0⟩ := rfl
@[simp] theorem sqrK_val (x : K) : (sqrK x).val = x ^ 2 := rfl
@[simp] theorem sqrK_cost (x : K) : (sqrK x).cost = ⟨0, 1, 0, 0, 0, 0⟩ := rfl
@[simp] theorem cmulK_val (x k : K) : (cmulK x k).val = x * k := rfl
@[simp] theorem cmulK_cost (x k : K) : (cmulK x k).cost = ⟨0, 0, 1, 0, 0, 0⟩ := rfl
@[simp] theorem addK_val (x y : K) : (addK x y).val = x + y := rfl
@[simp] theorem addK_cost (x y : K) : (addK x y).cost = ⟨0, 0, 0, 1, 0, 0⟩ := rfl
@[simp] theorem subK_val (x y : K) : (subK x y).val = x - y := rfl
@[simp] theorem subK_cost (x y : K) : (subK x y).cost = ⟨0, 0, 0, 1, 0, 0⟩ := rfl
@[simp] theorem dblK_val (x : K) : (dblK x).val = 2 * x := rfl
@[simp] theorem dblK_cost (x : K) : (dblK x).cost = ⟨0, 0, 0, 1, 0, 0⟩ := rfl

variable {E : Type*} [Monoid E]

/-- `M_{p²}`: a multiplication in the quadratic extension. -/
def mulE (x y : E) : Counted E := ⟨x * y, ⟨0, 0, 0, 0, 1, 0⟩⟩
/-- `S_{p²}`: a squaring in the quadratic extension. -/
def sqrE (x : E) : Counted E := ⟨x ^ 2, ⟨0, 0, 0, 0, 0, 1⟩⟩

@[simp] theorem mulE_val (x y : E) : (mulE x y).val = x * y := rfl
@[simp] theorem mulE_cost (x y : E) : (mulE x y).cost = ⟨0, 0, 0, 0, 1, 0⟩ := rfl
@[simp] theorem sqrE_val (x : E) : (sqrE x).val = x ^ 2 := rfl
@[simp] theorem sqrE_cost (x : E) : (sqrE x).cost = ⟨0, 0, 0, 0, 0, 1⟩ := rfl

end Primitives

end CostModel
