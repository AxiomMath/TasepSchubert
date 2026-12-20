/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Tower.ConstructionFlags
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TensorTotalComplex
import TasepSchubert.Proof.Chow.PullbackRank

/-!
# Starting the incidence tower over its base

Even at stage zero the ambient is the full truncated shifted bundle. The unique flag up to
isomorphism over any test scheme consists only of a rank-zero summand. Thus its representing
scheme is the original base, with the identity projection.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow Scheme.Modules
open CategoryTheory.Limits hiding pullback
open TasepSchubert.Bridge

universe u

/-- The full truncated shift space is a vector bundle when the original ambient is one. -/
theorem isVectorBundle_shiftBundle {S : Scheme.{u}} (E : S.Modules) (hE : IsVectorBundle E)
    (m : ℕ) : IsVectorBundle (shiftBundle E m) :=
  (isVectorBundle_iff _).mpr (Stacks.Chow.isFiniteLocallyFree_biproduct _ rfl
    (fun _ : Fin (m + 1) => E) (fun _ => (isVectorBundle_iff _).mp hE))

/-- The starting flag in the full ambient, using the zero member of the base flag. -/
def initialStageFlag {S : Scheme.{u}} {E : S.Modules} {r : ℕ} (F : BundleFlag E r)
    (hF : IsIso (F.incl (Fin.last r))) (m : ℕ) :
    BundleFlag ((pullback (𝟙 S)).obj (shiftBundle E m)) 0 := by
  let := hF
  have hEr : HasRank E r := hasRank_of_iso (asIso (F.incl (Fin.last r))) (F.rank _)
  have hE : IsVectorBundle E := (isVectorBundle_iff _).mpr (finLocFree_of_rank
    ((hasRank_iff E r).mp hEr))
  have := (isVectorBundle_iff _).mp (isVectorBundle_shiftBundle E hE m)
  exact emptyBundleFlag ((isVectorBundle_iff _).mpr (finLocFree_pullback (𝟙 S) _)) (F.rank 0)

/-- Any rank-zero flag is the pullback of a rank-zero flag over the identity, uniquely over
its structure map. This includes nonreduced test schemes and arbitrary presentations of zero. -/
theorem existsUnique_lift_initial {S T : Scheme.{u}} {V : S.Modules}
    (W : BundleFlag ((pullback (𝟙 S)).obj V) 0) (f : T ⟶ S)
    (U : BundleFlag ((pullback f).obj V) 0) : ∃! g, IsBundleFlagLift W U g := by
  refine ⟨f, ⟨Category.comp_id f, fun j => ?_⟩,
    fun g h => (Category.comp_id g).symm.trans h.1⟩
  have hU := isZero_of_hasRank_zero
    (show HasRank (U.obj j) 0 by simpa [Fin.eq_zero j] using U.rank j)
  have hW : HasRank (W.obj j) 0 := by simpa [Fin.eq_zero j] using W.rank j
  exact ⟨hU.iso (isZero_of_hasRank_zero (hW.pullback f)), hU.eq_of_src _ _⟩

/-- For zero moves this starting scheme represents the entire incidence functor. -/
theorem isIncidenceFlagScheme_empty {S : Scheme.{u}} {E : S.Modules} {n : ℕ}
    (A : ExtractionData n 0) (hA : A.Valid) (F : BundleFlag E (n - 1))
    (hF : IsIso (F.incl (Fin.last (n - 1)))) :
    IsIncidenceFlagScheme A hA F (𝟙 S) (initialStageFlag F hF 0) :=
  ⟨fun i => Fin.elim0 i, fun _ f U _ => existsUnique_lift_initial _ f U⟩

end TasepSchubert.Tower
