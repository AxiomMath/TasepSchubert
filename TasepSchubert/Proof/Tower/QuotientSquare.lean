/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.Algebra.Homology.ShortComplex.Pullback
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import TasepSchubert.Attr

/-!
# Recovering an extension from its image in the quotient

The last step of a flag between `A` and `B` gives a subobject of `B/A`. Pulling that
subobject back along the quotient projection recovers the original flag step. The assertion
is in an abelian category and hence applies to sheaves of modules on any test scheme.
-/

public section

namespace TasepSchubert.Tower

open CategoryTheory Limits

/-- The middle flag step is the inverse image of its quotient, as a subobject. -/
@[tasep_schubert "lem_geometry_quotient_square"]
theorem quotient_extension_square {C : Type*} [Category* C] [Abelian C] {A D B : C}
    (a : A ⟶ D) [Mono a] (d : D ⟶ B) [Mono d] :
    let i := cokernel.map a (a ≫ d) (𝟙 A) d (by simp)
    Mono i ∧ IsPullback (cokernel.π a) d i (cokernel.π (a ≫ d)) := by
  intro i
  have initial : IsPullback a (𝟙 A) d (a ≫ d) := by
    apply IsPullback.of_isLimit (c := PullbackCone.mk a (𝟙 A) (by simp))
    refine PullbackCone.IsLimit.mk _ (fun s => s.snd) (fun s => ?_) (by simp) ?_
    · apply (cancel_mono d).mp
      simpa using s.condition.symm
    · intro s m _ hm
      simpa using hm
  refine ⟨Abelian.mono_cokernel_map_of_isPullback initial, ?_⟩
  let S := ShortComplex.mk a (cokernel.π a) (cokernel.condition _)
  let T := ShortComplex.mk (a ≫ d) (cokernel.π (a ≫ d)) (cokernel.condition _)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel a)
  have hT : T.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel (a ≫ d))
  have w : S.g ≫ i = d ≫ T.g := by simp [S, T, i, cokernel.map]
  let b := pullback.lift S.g d w
  let φ : S ⟶ T.pull i :=
    { τ₁ := 𝟙 A, τ₂ := b, τ₃ := 𝟙 _
      comm₁₂ := by
        apply pullback.hom_ext <;> simp [b, S, T, ShortComplex.pull]
      comm₂₃ := by simp [b, ShortComplex.pull] }
  have : IsIso b := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃' φ hS (hT.pull i)
    (by change IsIso (𝟙 A); infer_instance) (by change IsIso (𝟙 (cokernel a)); infer_instance)
  exact (IsPullback.of_hasPullback i T.g).of_iso' (asIso b) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp [b, S]) (by simp [b]) (by simp) (by simp [T])

end TasepSchubert.Tower
