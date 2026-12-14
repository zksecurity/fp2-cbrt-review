module

public import Fp2Cbrt.Cost.BinaryChain
public import Fp2Cbrt.Cost.Recipe
public import Fp2Cbrt.Cost.Chains.Pp254
public import Fp2Cbrt.Cost.Chains.Bls377
public import Fp2Cbrt.Cost.Chains.Pp381
public import Fp2Cbrt.Cost.Chains.Ip381
public import Fp2Cbrt.Cost.Chains.Ip575

/-!
# Choosing the exponentiation chain by field size

Five Go helpers use fixed addition chains. The ip765 helper runs binary exponentiation,
which is also the fallback for every other size. The choice depends only on the field.
-/

@[expose] public section

namespace CostModel

/-- The `pp254` base-field prime (`q[base10]` in `fp/pp254/element.go`). -/
def pp254P : ℕ :=
  21888242871839275222246405745257275088696311157297823662689037894645226208583

/-- The BLS12-377 base-field prime (`q[base10]` in `fp/pp377/element.go`). -/
def bls377P : ℕ :=
  258664426012969094010652733694893533536393512754914660539884262666720468348340822774968888139573360124440321458177

/-- The `pp381` base-field prime (`q[base10]` in `fp/pp381/element.go`). -/
def pp381P : ℕ :=
  4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787

/-- The `ip381` base-field prime (`q[base10]` in `fp/ip381/element.go`). -/
def ip381P : ℕ :=
  4203778493121188333927231573184267390825157729783544969212256889076020608921943612594734949556813509529418074161151

/-- The `ip575` base-field prime (`q[base10]` in `fp/ip575/element.go`). -/
def ip575P : ℕ :=
  67146339462424863739081739104943280107193862353649308101669462493970145097281112376316366694360904792097805328547350328456718241735621910518533038201490528008610041657556991

/-- The Go chain for the field size, falling back to square-and-multiply. -/
def defaultChain (q : ℕ) : Chain :=
  if q = pp254P then pp254Chain else
  if q = bls377P then bls377Chain else
  if q = pp381P then pp381Chain else
  if q = ip381P then ip381Chain else
  if q = ip575P then ip575Chain else
  powChain (recipeH q)

@[simp] theorem defaultChain_pp254 : defaultChain pp254P = pp254Chain := rfl

@[simp] theorem defaultChain_bls377 : defaultChain bls377P = bls377Chain := rfl

@[simp] theorem defaultChain_pp381 : defaultChain pp381P = pp381Chain := rfl

@[simp] theorem defaultChain_ip381 : defaultChain ip381P = ip381Chain := rfl

@[simp] theorem defaultChain_ip575 : defaultChain ip575P = ip575Chain := rfl

theorem pp254Chain_exponent_recipe : pp254Chain.exponent = recipeH pp254P := by
  decide +kernel

theorem bls377Chain_exponent_recipe : bls377Chain.exponent = recipeH bls377P := by
  decide +kernel

theorem pp381Chain_exponent_recipe : pp381Chain.exponent = recipeH pp381P := by
  decide +kernel

theorem ip381Chain_exponent_recipe : ip381Chain.exponent = recipeH ip381P := by
  decide +kernel

theorem ip575Chain_exponent_recipe : ip575Chain.exponent = recipeH ip575P := by
  decide +kernel

/-- Every selected chain computes the exponent required by the fused root recipe. -/
theorem defaultChain_exponent (q : ℕ) : (defaultChain q).exponent = recipeH q := by
  unfold defaultChain
  split_ifs with h h h h h
  · subst q; exact pp254Chain_exponent_recipe
  · subst q; exact bls377Chain_exponent_recipe
  · subst q; exact pp381Chain_exponent_recipe
  · subst q; exact ip381Chain_exponent_recipe
  · subst q; exact ip575Chain_exponent_recipe
  · exact powChain_exponent _

end CostModel
