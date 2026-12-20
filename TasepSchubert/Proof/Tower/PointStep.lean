/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.MatrixLocus
public import TasepSchubert.Proof.Tower.Fiber
public import TasepSchubert.Proof.Tower.Indices

/-!
# The projective-space fibers of the incidence flags on complex points

For the actual extraction schedule, the flag-extension condition has no extra containment
or rank hypotheses. This statement concerns the set of complex points, and does not assert
representability on schemes.
-/

public section

namespace TasepSchubert.Tower

open MatrixLocus
open scoped LinearAlgebra.Projectivization

/-- The shifted flag used at a step has already been chosen. -/
theorem lambdaIndex_le {n m : ℕ} (A : ExtractionData n m) (i : Fin m) :
    (lambdaIndex A i).val ≤ i.val := Nat.sub_le ..

/-- The fiber of the actual extraction schedule over a fixed prefix is the projectivization
of a vector space of dimension `b - d + 1`. The prefix lives in the same shift space as the
extension. The ambient cutoff can be larger to allow further extensions. -/
theorem extraction_point_step {n s M : ℕ} (A : ExtractionData n (s + 1)) (hA : A.Valid)
    (hs : s ≤ M)
    (W : TowerFlag n M (A.b ∘ Fin.castSucc) (prefixLambda (lambdaIndex A) (lambdaIndex_le A))) :
    let Q := subspaceQuotient (nextBound W) (W.space (Fin.last s))
    Nonempty (flagFiber (lambdaIndex_le A) W ≃ ℙ ℂ Q) ∧
      Module.finrank ℂ Q = A.b (Fin.last s) - A.d (Fin.last s) + 1 := by
  let hl : Monotone (lambdaIndex A) := fun _ _ hij => lambda_monotone A hij
  have hp := previous_le_nextBound (lambdaIndex_le A) hA.1 hl W
  refine ⟨⟨pointFiberEquiv (lambdaIndex_le A) W hp⟩, ?_⟩
  exact nextQuotient_finrank_of_lambda (lambdaIndex_le A) W hp hs (hA.2 _)
    (incoming_le_index A _) (incoming_le_width A hA.1 _) rfl

end TasepSchubert.Tower
