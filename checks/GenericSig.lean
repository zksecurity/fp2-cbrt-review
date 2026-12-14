import CostModel
-- The generic algorithm's only instance argument is `[Monad M]`: the carriers `R`, `X` and the
-- monad `M` are abstract, and everything else is the interface `Ops M R X` or ℕ/Chain/Profile data.
#check @CostModel.algorithm1G
#check @CostModel.Ops.ofFields
#check @CostModel.Chain.runG
#check @CostModel.Ops.lucasG
#check @CostModel.Ops.mainG
#print CostModel.Ops
-- Uncounted arithmetic on the abstract carriers does not elaborate (each reports an error,
-- which `#check_failure` turns into an info message):
#check_failure (fun {M : Type → Type} [Monad M] {R X : Type} (_ : CostModel.Ops M R X) (a b : R) =>
  a * b)
#check_failure (fun {M : Type → Type} [Monad M] {R X : Type} (_ : CostModel.Ops M R X) (a b : R) =>
  a + b)
#check_failure (fun {M : Type → Type} [Monad M] {R X : Type} (_ : CostModel.Ops M R X) (_ : R) =>
  (2 : R))
#check_failure (fun {M : Type → Type} [Monad M] {R X : Type} (_ : CostModel.Ops M R X) (a b : R) =>
  if a = b then a else b)
-- Nor can a counted operation be run and its cost dropped: with `M` abstract there is no way to
-- get the `R` out of `ops.mul a b : M R` except by binding it, and binding adds its cost.
#check_failure (fun {M : Type → Type} [Monad M] {R X : Type} (ops : CostModel.Ops M R X) (a b : R) =>
  (ops.mul a b).val)
#check_failure (fun {M : Type → Type} [Monad M] {R X : Type} (ops : CostModel.Ops M R X) (a b : R) =>
  (pure ((ops.mul a b).1) : M R))
