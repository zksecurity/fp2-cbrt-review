module

public import Fp2Cbrt.Cost.Cost

/-!
# Addition chains as data

A chain is a list of steps over registers. Register `0` holds the input `w`; each step
appends one register, computed from earlier ones by a squaring or a multiplication; the
output is the last register. Out-of-range reads give the neutral element (exponent `0`,
value `1`), so every list of steps is a chain and no well-formedness predicate is needed.
-/

@[expose] public section

namespace CostModel

/-- One step of an addition chain, reading registers by index. -/
inductive Step where
  /-- Square register `i`. -/
  | sqr (i : ℕ)
  /-- Multiply registers `i` and `j`. -/
  | mul (i j : ℕ)
  deriving DecidableEq, Repr

/-- An addition chain: the steps in order of execution. -/
abbrev Chain := List Step

namespace Step

/-- The exponent produced by a step, given the exponents already in the registers. -/
def exp (es : List ℕ) : Step → ℕ
  | sqr i => es.getD i 0 + es.getD i 0
  | mul i j => es.getD i 0 + es.getD j 0

variable {K : Type*} [Field K]

/-- Counted execution of one step on register values. -/
def runK (rs : List K) : Step → Counted K
  | sqr i => sqrK (rs.getD i 1)
  | mul i j => mulK (rs.getD i 1) (rs.getD j 1)

end Step

namespace Chain

/-- Register exponents after running the remaining steps on registers with exponents `es`. -/
def expsFrom : Chain → List ℕ → List ℕ
  | [], es => es
  | s :: ss, es => expsFrom ss (es ++ [s.exp es])

/-- The exponent computed by the chain: `run w = w ^ exponent`. -/
def exponent (c : Chain) : ℕ := ((expsFrom c [1]).getLast?).getD 0

/-- Number of squaring steps (`S_h` for the chain computing `w^h`). -/
def sqrs : Chain → ℕ
  | [] => 0
  | .sqr _ :: c => sqrs c + 1
  | .mul _ _ :: c => sqrs c

/-- Number of multiplication steps (`M_h` for the chain computing `w^h`). -/
def muls : Chain → ℕ
  | [] => 0
  | .sqr _ :: c => muls c
  | .mul _ _ :: c => muls c + 1

variable {K : Type*} [Field K]

/-- Counted execution of the remaining steps on registers `rs`; returns all registers. -/
def runFrom : Chain → List K → Counted (List K)
  | [], rs => pure rs
  | s :: ss, rs => do
    let v ← s.runK rs
    runFrom ss (rs ++ [v])

/-- Counted evaluation of the chain on the input `w`. -/
def run (c : Chain) (w : K) : Counted K := do
  let rs ← runFrom c [w]
  pure ((rs.getLast?).getD 1)

theorem step_run (s : Step) (w : K) (es : List ℕ) :
    (s.runK (es.map (w ^ ·))).val = w ^ s.exp es ∧
      (s.runK (es.map (w ^ ·))).cost = ⟨(muls [s]), (sqrs [s]), 0, 0, 0, 0⟩ := by
  have hd (i : ℕ) : (es.map (w ^ ·)).getD i 1 = w ^ es.getD i 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases es[i]? <;> simp
  cases s with
  | sqr i => simp only [Step.runK, Step.exp, hd, sqrK_val, sqrK_cost, pow_add, sq]; simp [muls, sqrs]
  | mul i j => simp only [Step.runK, Step.exp, hd, mulK_val, mulK_cost, pow_add]; simp [muls, sqrs]

theorem runFrom_spec (c : Chain) (w : K) (es : List ℕ) :
    (runFrom c (es.map (w ^ ·))).val = (expsFrom c es).map (w ^ ·) ∧
      (runFrom c (es.map (w ^ ·))).cost = ⟨muls c, sqrs c, 0, 0, 0, 0⟩ := by
  induction c generalizing es with
  | nil => simp [runFrom, expsFrom, muls, sqrs]
  | cons s ss ih =>
    obtain ⟨hv, hc⟩ := step_run s w es
    have hr : es.map (w ^ ·) ++ [(s.runK (es.map (w ^ ·))).val] =
        (es ++ [s.exp es]).map (w ^ ·) := by simp [hv]
    simp only [runFrom, expsFrom, Counted.bind_val, Counted.bind_cost, hr, (ih _).1,
      (ih _).2, hc, true_and]
    cases s <;> simp [muls, sqrs] <;> omega

/-- The counted chain computes `w ^ exponent` with exactly `muls` M and `sqrs` S. -/
@[simp] theorem run_val (c : Chain) (w : K) : (c.run w).val = w ^ c.exponent := by
  have h := (runFrom_spec c w [1]).1
  simp only [List.map_cons, pow_one, List.map_nil] at h
  simp only [run, exponent, Counted.bind_val, h, Counted.pure_val, List.getLast?_map]
  rw [← pow_zero w, Option.getD_map]

@[simp] theorem run_cost (c : Chain) (w : K) :
    (c.run w).cost = ⟨c.muls, c.sqrs, 0, 0, 0, 0⟩ := by
  have h := (runFrom_spec c w [1]).2
  simp only [List.map_cons, pow_one, List.map_nil] at h
  simp [run, h]

end Chain

end CostModel
