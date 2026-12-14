module

public import Fp2Cbrt.Cost.Chain
public import Fp2Cbrt.Cost.Recipe
public import Fp2Cbrt.PaperBase

/-!
# The counted Algorithm 1

`algorithm1Counted` follows the branch structure of `Fp2Cbrt.algorithm1Direct` and performs
the operation sequences of the Go reference implementation (`cbrtOkeyaSakurai`,
`lucasV2`, `cbrtVerifyAndAdjust`, the `HamburgCbrtAndWInvBody` strings), counted with the
paper's classes. Each phase is a separate counted function; `Fp2Cbrt/Cost/Values.lean`
proves its value and `CostModel/Phases.lean` its cost. `algorithm1Counted` is equal, as a
`Counted` value, to `Fp2Cbrt.algorithm1Run` (`Fp2Cbrt/Cost/Bridge.lean`).
-/

@[expose] public section

namespace CostModel

open Fp2Cbrt QuadraticAlgebra

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {c : K}

local notation "E" => QuadraticAlgebra K (-c) 0
local notation "q" => Fintype.card K
local notation "ι" => algebraMap K E

/-! ## Shared primitives -/

/-- Multiplication of an extension element by a base-field constant, coordinate-wise:
`2 C_p`. -/
def cmulE (z : E) (k : K) : Counted E := do
  let a ← cmulK z.re k
  let b ← cmulK z.im k
  pure ⟨a, b⟩

/-- Base-field cube check: `z² (S)`, `z³ = z²·z (M)`, compare (free). -/
def checkK (n z : K) : Counted (Option K) := do
  let z2 ← sqrK z
  let z3 ← mulK z2 z
  pure (if z3 = n then some z else none)

/-- Extension-field cube check: `z² (S_{p²})`, `z³ = z²·z (M_{p²})`, compare (free). -/
def checkE (x z : E) : Counted (Option E) := do
  let z2 ← sqrE z
  let z3 ← mulE z2 z
  pure (if z3 = x then some z else none)

/-- Base-field adjustment (`verifyAndAdjust ζ n m₀`): `c₀ = m₀²·m₀`; if `c₀ ≠ n`, try
`c₀·ω²` with `ω² := ζ³` and correct `m₀·ζ`; else `c₀·ω` with `ω := ζ⁶` and correct `m₀·ζ²`.
-- CHOICE: the constants `ζ³`, `(ζ³)² = ζ⁶` and `ζ²` are precomputed (input-independent),
-- so each multiplication by them is one `C_p`. -/
def adjustK (ζ n m0 : K) : Counted (Option K) := do
  let m2 ← sqrK m0
  let c0 ← mulK m2 m0
  if c0 = n then pure (some m0) else do
  let c1 ← cmulK c0 (ζ ^ 3)
  if c1 = n then do
    let m ← cmulK m0 ζ
    pure (some m)
  else do
  let c2 ← cmulK c0 ((ζ ^ 3) ^ 2)
  if c2 = n then do
    let m ← cmulK m0 (ζ ^ 2)
    pure (some m)
  else pure none

/-! ## Step 1: prepare `n`, `U`, `w` -/

/-- Values shared by the later phases. -/
structure Prep (K : Type*) where
  /-- `x₀²` -/
  x0sq : K
  /-- `c·x₁²` -/
  cx1sq : K
  /-- the norm `n = x₀² + c·x₁²` -/
  n : K
  /-- `x₀x₁` -/
  x01 : K
  /-- `U = −16c·n·(x₀x₁)²` -/
  U : K
  /-- `U²` -/
  U2 : K
  /-- `U³` -/
  U3 : K
  /-- `w = U³·n` -/
  w : K

/-- Prepare: `4M 4S 2C 1A`.
-- CHOICE: `−16c` is a precomputed constant (one `C_p`). -/
def prepareK (x : E) : Counted (Prep K) := do
  let x0sq ← sqrK x.re
  let x1sq ← sqrK x.im
  let cx1sq ← cmulK x1sq c
  let n ← addK x0sq cx1sq
  let x01 ← mulK x.re x.im
  let x01sq ← sqrK x01
  let un ← mulK x01sq n
  let U ← cmulK un (-16 * c)
  let U2 ← sqrK U
  let U3 ← mulK U2 U
  let w ← mulK U3 n
  pure ⟨x0sq, cx1sq, n, x01, U, U2, U3, w⟩

/-! ## Step 2: fused exponentiation -/

/-- Form `χ = w·t^s` and extract `w⁻¹ = χ^a·t^b` with the class's Go program
(`HamburgCbrtAndWInvBody`). Returns `(χ, w⁻¹)`. -/
def extractK (q' : ℕ) (w t : K) : Counted (K × K) :=
  if q' % 9 = 7 then do
    let χ ← mulK w t
    let cw2 ← sqrK χ
    let cw4 ← sqrK cw2
    let cw5 ← mulK cw4 χ
    let tw2 ← sqrK t
    let tw4 ← sqrK tw2
    let wi ← mulK cw5 tw4
    pure (χ, wi)
  else if q' % 9 = 4 then do
    let tw2 ← sqrK t
    let χ ← mulK w tw2
    let cw2 ← sqrK χ
    let tw4 ← sqrK tw2
    let wi ← mulK tw4 t
    let wi ← mulK wi cw2
    pure (χ, wi)
  else if q' % 27 = 10 then do
    let tw2 ← sqrK t
    let χ ← mulK w tw2
    let cw2 ← sqrK χ
    let cw4 ← sqrK cw2
    let cw8 ← sqrK cw4
    let tw4 ← sqrK tw2
    let tw8 ← sqrK tw4
    let wi ← mulK tw8 tw2
    let wi ← mulK wi t
    let wi ← mulK wi cw8
    pure (χ, wi)
  else do
    let χ ← mulK w t
    let cw2 ← sqrK χ
    let tw2 ← sqrK t
    let tw4 ← sqrK tw2
    let tw8 ← sqrK tw4
    let wi ← mulK tw8 tw2
    let cw4 ← sqrK cw2
    let cw8 ← sqrK cw4
    let cw16 ← sqrK cw8
    let cw17 ← mulK cw16 χ
    let wi ← mulK wi cw17
    pure (χ, wi)

/-- FusedExp: `t = w^h` by the chain, `(χ, w⁻¹)` by extraction, then
`U⁻¹ = U²·n·w⁻¹`, `m₀ = χ·U⁻¹`, `n⁻¹ = U³·w⁻¹`. Returns `(m₀, n⁻¹, U⁻¹)`. -/
def fusedK (chain : Chain) (p : Prep K) : Counted (K × K × K) := do
  let t ← chain.run p.w
  let r ← extractK q p.w t
  let ui1 ← mulK p.U2 p.n
  let ui ← mulK ui1 r.2
  let m0 ← mulK r.1 ui
  let ni ← mulK p.U3 r.2
  pure (m0, ni, ui)

/-- FusedExp followed, in the adjusted profiles, by the base-field adjustment
(mirrors `Fp2Cbrt.paperFused`). -/
def fusedAdjK (params : PaperParams K) (chain : Chain) (p : Prep K) :
    Counted (Option (K × K × K)) := do
  let f ← fusedK chain p
  match params with
  | .direct _ => pure (some f)
  | .adjusted _ ζ _ => do
    let m ← adjustK ζ p.n f.1
    pure (m.map fun m => (m, f.2))

/-! ## Steps 3–5: trace, ladder, recovery, verification -/

/-- Torus trace: `d = x₀² − c·x₁²` (A), `halfTau = d·n⁻¹` (M), `τ = 2·halfTau` (A). -/
def traceK (x0sq cx1sq ni : K) : Counted (K × K) := do
  let d ← subK x0sq cx1sq
  let h ← mulK d ni
  let τ ← dblK h
  pure (h, τ)

/-- Binary Lucas ladder, mirroring `Fp2Cbrt.lucasPair`: returns `(V_e(τ), V_{e+1}(τ))`. -/
def lucasK (τ : K) (e : ℕ) : Counted (K × K) :=
  if e = 0 then pure (2, τ)
  else if e = 1 then do
    let s ← sqrK τ
    let r ← subK s 2
    pure (τ, r)
  else do
    let V ← lucasK τ (e / 2)
    let p ← mulK V.1 V.2
    let u ← subK p τ
    if e % 2 = 0 then do
      let s ← sqrK V.1
      let r ← subK s 2
      pure (r, u)
    else do
      let s ← sqrK V.2
      let r ← subK s 2
      pure (u, r)
termination_by e
decreasing_by omega

/-- Inversion-free recovery (all base field): `15M 2S 2C 5A`.
Inputs: `x`, `n`, `x₀x₁`, `n⁻¹`, `U⁻¹`, `halfTau`, `(V_e, V_{e+1})`, `m`. -/
def recoverK (x : E) (n x01 ni ui halfTau : K) (V : K × K) (m : K) : Counted E := do
  let n2 ← sqrK n
  let n3 ← mulK n2 n
  let di ← mulK n3 ui
  let b2 ← dblK x01
  let B ← mulK b2 ni
  let hv ← mulK halfTau V.1
  let W0 ← subK V.2 hv
  let W1 ← mulK B V.1
  let B2 ← dblK B
  let k ← mulK B2 di
  let g ← mulK W1 k
  let gc ← cmulK g c
  let γ1 ← mulK W0 k
  let m2 ← sqrK m
  let mi ← mulK m2 ni
  let a1 ← mulK x.re (-gc)
  let a2 ← mulK x.im γ1
  let a3 ← cmulK a2 c
  let a4 ← addK a1 a3
  let z0 ← mulK a4 mi
  let b1 ← mulK x.im (-gc)
  let b2' ← mulK x.re γ1
  let b3 ← subK b1 b2'
  let z1 ← mulK b3 mi
  pure ⟨z0, z1⟩

/-- Verification: `z² (S_{p²})`, `z³ (M_{p²})`; direct profiles only compare; adjusted
profiles try `z³·ω²` / `z³·ω` (2C each) and correct `z·ζ` / `z·ζ²` (2C each). -/
def verifyK (params : PaperParams K) (x z : E) : Counted (Option E) :=
  match params with
  | .direct _ => checkE x z
  | .adjusted _ ζ _ => do
    let z2 ← sqrE z
    let z3 ← mulE z2 z
    if z3 = x then pure (some z) else do
    let c1 ← cmulE z3 (ζ ^ 3)
    if c1 = x then do
      let r ← cmulE z ζ
      pure (some r)
    else do
    let c2 ← cmulE z3 ((ζ ^ 3) ^ 2)
    if c2 = x then do
      let r ← cmulE z (ζ ^ 2)
      pure (some r)
    else pure none

/-- Steps 3–4 (trace, ladder with `e = (q+2)/3`, recovery) after a successful fused step
with outputs `(m, n⁻¹, U⁻¹)`; returns the candidate `z`. -/
def recoveredK (x : E) (p : Prep K) (m ni ui : K) : Counted E := do
  let tr ← traceK p.x0sq p.cx1sq ni
  let V ← lucasK tr.2 ((q + 2) / 3)
  recoverK x p.n p.x01 ni ui tr.1 V m

/-- Steps 3–5: the candidate, then the final verification. -/
def tailK (params : PaperParams K) (x : E) (p : Prep K) (m ni ui : K) :
    Counted (Option E) := do
  let z ← recoveredK x p m ni ui
  verifyK params x z

/-- Main path (both coordinates nonzero). -/
def mainK (params : PaperParams K) (chain : Chain) (x : E) : Counted (Option E) := do
  let p ← prepareK x
  let o ← fusedAdjK params chain p
  match o with
  | none => pure none
  | some (m, ni, ui) => tailK params x p m ni ui

/-! ## Axes -/

/-- Axis candidate `a·(a^h)^s` (mirrors `Fp2Cbrt.tableCandidate`): chain, then for `s = 2`
one squaring, then one multiplication. -/
def candidateK (chain : Chain) (a : K) : Counted K := do
  let t ← chain.run a
  if recipeS q = 2 then do
    let t2 ← sqrK t
    mulK a t2
  else mulK a t

/-- Base-field root on an axis (mirrors `Fp2Cbrt.paperBaseRoot`). -/
def baseRootK (params : PaperParams K) (chain : Chain) (a : K) : Counted (Option K) := do
  let m ← candidateK chain a
  match params with
  | .direct _ => checkK a m
  | .adjusted _ ζ _ => adjustK ζ a m

/-! ## Algorithm 1 -/

/-- Counted Algorithm 1, with the branch structure of `Fp2Cbrt.algorithm1Direct`.
-- CHOICE: on the imaginary axis `x₁/(−c)` is computed as `x₁·(−c)⁻¹`, one `C_p` with the
-- precomputed constant `(−c)⁻¹`. -/
def algorithm1Counted (params : PaperParams K) (chain : Chain) (x : E) :
    Counted (Option E) :=
  if x.im = 0 then do
    let r ← baseRootK params chain x.re
    pure (r.map ι)
  else if x.re = 0 then do
    let a ← cmulK x.im (-c)⁻¹
    let r ← baseRootK params chain a
    match r with
    | none => pure none
    | some a => checkE x ⟨0, a⟩
  else mainK params chain x

end CostModel
