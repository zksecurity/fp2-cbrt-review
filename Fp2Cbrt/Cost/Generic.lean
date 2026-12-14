module

public import Fp2Cbrt.Cost.Counted

/-!
# Algorithm 1 over an abstract field interface

## The guarantee

`algorithm1G` is the counted Algorithm 1 written once over two *abstract* carrier types:
`R` for base-field values and `X` for extension-field values, in an *abstract* monad `M`.
The only instance in scope is `[Monad M]`; there is none on `R` or `X` (no `Field`, `Mul`, `Add`,
`Neg`, `OfNat`, `DecidableEq`, ...). The only functions that take or produce values of `R` or `X`
are the fields of the interface `Ops M R X` passed as an argument. Since the definitions are
polymorphic in `R` and `X`, Lean will not elaborate `x * y`, `x + y`, `-x`, `2`, `x = y` (as a
decision) or `x⁻¹` on these types. And since they are polymorphic in `M`, the result of a counted
operation (`ops.mul a b : M R`) cannot be projected out (`.val` does not exist for an abstract
`M`): the only way to use it is to bind it, and binding is what accumulates its cost. So every
value the algorithm computes comes from an interface call whose cost is kept, and every
arithmetic operation is one of the counted ones (`mul`, `sqr`, `add`, `sub`, `dbl`, `cmul`,
`mulE`, `sqrE`). Instantiated with `M := Counted` (`fieldOps` in `Fp2Cbrt/Cost/Bridge.lean`),
each ticks exactly one counter. This is checked by the type checker, not by reading the code;
`checks/GenericSig.lean` shows the rejected terms.

## What is free, and why

* `eq`, `eqE` (comparisons), `neg` (negation): free in the paper's cost model (§4: negations
  and comparisons are not counted).
* `mk`, `re`, `im`: building or taking apart an extension element is a pair of assignments.
* Literals `zero`, `one`, `two`.
* Multiplication by a constant (`cmul`) is counted as one `C_p`, but the constant must be one of
  the names in `Const` (c, −16c, (−c)⁻¹, ζ, ζ², ζ³, ζ⁶). These depend only on the field and are
  precomputed once per field. `cmul` cannot be used as a general multiplication counted as C
  instead of M, because its second argument is a name, not an `R` value.
* Natural-number data: `q`, the chain, loop counts and bit tests on `ℕ`, the profile. This is
  control flow, not arithmetic on field values.

## What is not covered

* The Go code. This is a model of the Go transcription; the correspondence of `algorithm1G` with
  `cbrtOkeyaSakurai`, `lucasV2` etc. is still established by reading (except for the ladder:
  `CostModel/GoLadder.lean`).
* Go's field arithmetic (Montgomery multiplication, the cost of a "free" negation or comparison,
  ...): an interface operation counts as one paper operation, whatever it costs on the machine.
* The interface does not restrict control flow: the algorithm may branch on `eq`. That is
  allowed by the paper (comparisons are free) and the cost theorems account for every branch.
-/

@[expose] public section

universe u

namespace CostModel

/-- The only constants a generic program may multiply by (each multiplication is one `C_p`).
All are input-independent and precomputed per field. -/
inductive Const where
  /-- `c`, where the extension is `F_p[i]/(i² + c)`. -/
  | c
  /-- `−16c` -/
  | negSixteenC
  /-- `(−c)⁻¹` -/
  | negCInv
  /-- a primitive ninth root of unity `ζ` (adjusted profiles only) -/
  | zeta
  /-- `ζ²` -/
  | zetaSq
  /-- `ζ³ = ω²` -/
  | zetaCube
  /-- `ζ⁶ = ω` -/
  | zetaSix
  deriving DecidableEq, Repr

/-- The two profiles of the paper: direct (`q ≡ 4, 7 mod 9`) and adjusted (`q ≡ 10, 19 mod 27`,
with the base-field and final adjustment by ninth roots of unity). -/
inductive Profile where
  | direct
  | adjusted
  deriving DecidableEq, Repr

/-- The interface: everything a generic program may do with base-field values `R` and
extension values `X`. Counted operations return `Counted`; the others are free. -/
structure Ops (M : Type u → Type u) (R X : Type u) where
  /-- Build an interface from its operations. -/
  ofFields ::
  /-- `M_p` -/
  mul : R → R → M R
  /-- `S_p` -/
  sqr : R → M R
  /-- `A_p` (addition) -/
  add : R → R → M R
  /-- `A_p` (subtraction) -/
  sub : R → R → M R
  /-- `A_p` (doubling) -/
  dbl : R → M R
  /-- `C_p`: multiplication by a named constant. -/
  cmul : R → Const → M R
  /-- `M_{p²}` -/
  mulE : X → X → M X
  /-- `S_{p²}` -/
  sqrE : X → M X
  /-- free: base-field comparison -/
  eq : R → R → Bool
  /-- free: extension comparison -/
  eqE : X → X → Bool
  /-- free: negation -/
  neg : R → R
  /-- free: `⟨re, im⟩` -/
  mk : R → R → X
  /-- free: real coordinate -/
  re : X → R
  /-- free: imaginary coordinate -/
  im : X → R
  /-- free literal `0` -/
  zero : R
  /-- free literal `1`.
  -- CHOICE: not in the spec's list. `Chain.runK` reads an out-of-range register as `1`
  -- (Chain.lean), so the generic chain runner needs the literal to agree with it on every
  -- chain, including ill-formed ones. A literal performs no arithmetic. -/
  one : R
  /-- free literal `2` -/
  two : R

namespace Ops

variable {M : Type u → Type u} [Monad M] {R X : Type u} (ops : Ops M R X)

/-! ## Shared primitives -/

/-- Extension element times a named base-field constant: `2 C_p`. -/
def cmulE (z : X) (k : Const) : M X := do
  let a ← ops.cmul (ops.re z) k
  let b ← ops.cmul (ops.im z) k
  pure (ops.mk a b)

/-- Base-field cube check: `S + M`, compare (free). -/
def checkG (n z : R) : M (Option R) := do
  let z2 ← ops.sqr z
  let z3 ← ops.mul z2 z
  pure (if ops.eq z3 n then some z else none)

/-- Extension cube check: `S_{p²} + M_{p²}`, compare (free). -/
def checkEG (x z : X) : M (Option X) := do
  let z2 ← ops.sqrE z
  let z3 ← ops.mulE z2 z
  pure (if ops.eqE z3 x then some z else none)

/-- Base-field adjustment (mirrors `adjustK`). -/
def adjustG (n m0 : R) : M (Option R) := do
  let m2 ← ops.sqr m0
  let c0 ← ops.mul m2 m0
  if ops.eq c0 n then pure (some m0) else do
  let c1 ← ops.cmul c0 .zetaCube
  if ops.eq c1 n then do
    let m ← ops.cmul m0 .zeta
    pure (some m)
  else do
  let c2 ← ops.cmul c0 .zetaSix
  if ops.eq c2 n then do
    let m ← ops.cmul m0 .zetaSq
    pure (some m)
  else pure none

/-! ## Chains -/

/-- Counted execution of one chain step (mirrors `Step.runK`). -/
def stepG (rs : List R) : Step → M R
  | .sqr i => ops.sqr (rs.getD i ops.one)
  | .mul i j => ops.mul (rs.getD i ops.one) (rs.getD j ops.one)

/-- Mirrors `Chain.runFrom`. -/
def runFromG : Chain → List R → M (List R)
  | [], rs => pure rs
  | s :: ss, rs => do
    let v ← ops.stepG rs s
    runFromG ss (rs ++ [v])

end Ops

/-- Counted evaluation of a chain through the interface (mirrors `Chain.run`). -/
def Chain.runG {M : Type u → Type u} [Monad M] {R X : Type u} (ops : Ops M R X) (c : Chain)
    (w : R) : M R := do
  let rs ← ops.runFromG c [w]
  pure ((rs.getLast?).getD ops.one)

namespace Ops

variable {M : Type u → Type u} [Monad M] {R X : Type u} (ops : Ops M R X)

/-! ## Step 1: prepare -/

/-- Mirrors `prepareK`: `4M 4S 2C 1A`. -/
def prepareG (x : X) : M (Prep R) := do
  let x0sq ← ops.sqr (ops.re x)
  let x1sq ← ops.sqr (ops.im x)
  let cx1sq ← ops.cmul x1sq .c
  let n ← ops.add x0sq cx1sq
  let x01 ← ops.mul (ops.re x) (ops.im x)
  let x01sq ← ops.sqr x01
  let un ← ops.mul x01sq n
  let U ← ops.cmul un .negSixteenC
  let U2 ← ops.sqr U
  let U3 ← ops.mul U2 U
  let w ← ops.mul U3 n
  pure ⟨x0sq, cx1sq, n, x01, U, U2, U3, w⟩

/-! ## Step 2: fused exponentiation -/

/-- Mirrors `extractK`. -/
def extractG (q' : ℕ) (w t : R) : M (R × R) :=
  if q' % 9 = 7 then do
    let χ ← ops.mul w t
    let cw2 ← ops.sqr χ
    let cw4 ← ops.sqr cw2
    let cw5 ← ops.mul cw4 χ
    let tw2 ← ops.sqr t
    let tw4 ← ops.sqr tw2
    let wi ← ops.mul cw5 tw4
    pure (χ, wi)
  else if q' % 9 = 4 then do
    let tw2 ← ops.sqr t
    let χ ← ops.mul w tw2
    let cw2 ← ops.sqr χ
    let tw4 ← ops.sqr tw2
    let wi ← ops.mul tw4 t
    let wi ← ops.mul wi cw2
    pure (χ, wi)
  else if q' % 27 = 10 then do
    let tw2 ← ops.sqr t
    let χ ← ops.mul w tw2
    let cw2 ← ops.sqr χ
    let cw4 ← ops.sqr cw2
    let cw8 ← ops.sqr cw4
    let tw4 ← ops.sqr tw2
    let tw8 ← ops.sqr tw4
    let wi ← ops.mul tw8 tw2
    let wi ← ops.mul wi t
    let wi ← ops.mul wi cw8
    pure (χ, wi)
  else do
    let χ ← ops.mul w t
    let cw2 ← ops.sqr χ
    let tw2 ← ops.sqr t
    let tw4 ← ops.sqr tw2
    let tw8 ← ops.sqr tw4
    let wi ← ops.mul tw8 tw2
    let cw4 ← ops.sqr cw2
    let cw8 ← ops.sqr cw4
    let cw16 ← ops.sqr cw8
    let cw17 ← ops.mul cw16 χ
    let wi ← ops.mul wi cw17
    pure (χ, wi)

/-- Mirrors `fusedK` (`q'` is the field size). -/
def fusedG (q' : ℕ) (chain : Chain) (p : Prep R) : M (R × R × R) := do
  let t ← chain.runG ops p.w
  let r ← ops.extractG q' p.w t
  let ui1 ← ops.mul p.U2 p.n
  let ui ← ops.mul ui1 r.2
  let m0 ← ops.mul r.1 ui
  let ni ← ops.mul p.U3 r.2
  pure (m0, ni, ui)

/-- Mirrors `fusedAdjK`. -/
def fusedAdjG (q' : ℕ) (profile : Profile) (chain : Chain) (p : Prep R) :
    M (Option (R × R × R)) := do
  let f ← ops.fusedG q' chain p
  match profile with
  | .direct => pure (some f)
  | .adjusted => do
    let m ← ops.adjustG p.n f.1
    pure (m.map fun m => (m, f.2))

/-! ## Steps 3–5 -/

/-- Mirrors `traceK`. -/
def traceG (x0sq cx1sq ni : R) : M (R × R) := do
  let d ← ops.sub x0sq cx1sq
  let h ← ops.mul d ni
  let τ ← ops.dbl h
  pure (h, τ)

/-- Mirrors `lucasK`. -/
def lucasG (τ : R) (e : ℕ) : M (R × R) :=
  if e = 0 then pure (ops.two, τ)
  else if e = 1 then do
    let s ← ops.sqr τ
    let r ← ops.sub s ops.two
    pure (τ, r)
  else do
    let V ← lucasG τ (e / 2)
    let p ← ops.mul V.1 V.2
    let u ← ops.sub p τ
    if e % 2 = 0 then do
      let s ← ops.sqr V.1
      let r ← ops.sub s ops.two
      pure (r, u)
    else do
      let s ← ops.sqr V.2
      let r ← ops.sub s ops.two
      pure (u, r)
termination_by e
decreasing_by omega

/-- Mirrors `recoverK`: `15M 2S 2C 5A`. -/
def recoverG (x : X) (n x01 ni ui halfTau : R) (V : R × R) (m : R) : M X := do
  let n2 ← ops.sqr n
  let n3 ← ops.mul n2 n
  let di ← ops.mul n3 ui
  let b2 ← ops.dbl x01
  let B ← ops.mul b2 ni
  let hv ← ops.mul halfTau V.1
  let W0 ← ops.sub V.2 hv
  let W1 ← ops.mul B V.1
  let B2 ← ops.dbl B
  let k ← ops.mul B2 di
  let g ← ops.mul W1 k
  let gc ← ops.cmul g .c
  let γ1 ← ops.mul W0 k
  let m2 ← ops.sqr m
  let mi ← ops.mul m2 ni
  let a1 ← ops.mul (ops.re x) (ops.neg gc)
  let a2 ← ops.mul (ops.im x) γ1
  let a3 ← ops.cmul a2 .c
  let a4 ← ops.add a1 a3
  let z0 ← ops.mul a4 mi
  let b1 ← ops.mul (ops.im x) (ops.neg gc)
  let b2' ← ops.mul (ops.re x) γ1
  let b3 ← ops.sub b1 b2'
  let z1 ← ops.mul b3 mi
  pure (ops.mk z0 z1)

/-- Mirrors `verifyK`. -/
def verifyG (profile : Profile) (x z : X) : M (Option X) :=
  match profile with
  | .direct => ops.checkEG x z
  | .adjusted => do
    let z2 ← ops.sqrE z
    let z3 ← ops.mulE z2 z
    if ops.eqE z3 x then pure (some z) else do
    let c1 ← ops.cmulE z3 .zetaCube
    if ops.eqE c1 x then do
      let r ← ops.cmulE z .zeta
      pure (some r)
    else do
    let c2 ← ops.cmulE z3 .zetaSix
    if ops.eqE c2 x then do
      let r ← ops.cmulE z .zetaSq
      pure (some r)
    else pure none

/-- Mirrors `recoveredK`: trace, ladder with `e = (q'+2)/3`, recovery. -/
def recoveredG (q' : ℕ) (x : X) (p : Prep R) (m ni ui : R) : M X := do
  let tr ← ops.traceG p.x0sq p.cx1sq ni
  let V ← ops.lucasG tr.2 ((q' + 2) / 3)
  ops.recoverG x p.n p.x01 ni ui tr.1 V m

/-- Mirrors `tailK`. -/
def tailG (q' : ℕ) (profile : Profile) (x : X) (p : Prep R) (m ni ui : R) :
    M (Option X) := do
  let z ← ops.recoveredG q' x p m ni ui
  ops.verifyG profile x z

/-- Mirrors `mainK`. -/
def mainG (q' : ℕ) (chain : Chain) (profile : Profile) (x : X) : M (Option X) := do
  let p ← ops.prepareG x
  let o ← ops.fusedAdjG q' profile chain p
  match o with
  | none => pure none
  | some (m, ni, ui) => ops.tailG q' profile x p m ni ui

/-! ## Axes -/

/-- Mirrors `candidateK`. -/
def candidateG (q' : ℕ) (chain : Chain) (a : R) : M R := do
  let t ← chain.runG ops a
  if recipeS q' = 2 then do
    let t2 ← ops.sqr t
    ops.mul a t2
  else ops.mul a t

/-- Mirrors `baseRootK`. -/
def baseRootG (q' : ℕ) (chain : Chain) (profile : Profile) (a : R) : M (Option R) := do
  let m ← ops.candidateG q' chain a
  match profile with
  | .direct => ops.checkG a m
  | .adjusted => ops.adjustG a m

end Ops

/-- **Algorithm 1 over the interface.** `q'` is the base-field size (only used through `ℕ`
arithmetic and bit tests), `chain` computes `w^h`, `profile` selects direct/adjusted.
Mirrors `algorithm1Counted`: on the real axis the base root is embedded as `mk r 0`, on the
imaginary axis `x₁/(−c)` is `cmul x₁ negCInv`. -/
def algorithm1G {M : Type u → Type u} [Monad M] {R X : Type u} (ops : Ops M R X) (q' : ℕ) (chain : Chain) (profile : Profile)
    (x : X) : M (Option X) :=
  if ops.eq (ops.im x) ops.zero then do
    let r ← ops.baseRootG q' chain profile (ops.re x)
    pure (r.map fun a => ops.mk a ops.zero)
  else if ops.eq (ops.re x) ops.zero then do
    let a ← ops.cmul (ops.im x) .negCInv
    let r ← ops.baseRootG q' chain profile a
    match r with
    | none => pure none
    | some a => ops.checkEG x (ops.mk ops.zero a)
  else ops.mainG q' chain profile x

end CostModel
