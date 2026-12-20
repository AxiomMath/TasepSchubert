/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Chow.ProjectiveComparison
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import StacksFrontier.AlgebraicGeometry.Modules.PullbackShortExactFlatScheme
import TasepSchubert.Bridge.ProjectiveLines
public import TasepSchubert.Proof.Chow.PullbackRank

/-!
# Flags on arbitrary test schemes

Pulling back a flag of subbundles does not require a flat base change. Each inclusion sits
in a short exact sequence with locally free quotient, so its pullback remains injective.
An ambient isomorphism allows the result to be read in an iterated or composite pullback.
-/

public noncomputable section

namespace TasepSchubert.Chow.BundleFlag

open AlgebraicGeometry CategoryTheory Scheme.Modules Bridge
open CategoryTheory.Limits hiding pullback

universe u

/-- Pull back a bundle flag and identify its ambient bundle by the specified isomorphism. -/
@[expose] def baseChange {X Y : Scheme.{u}} {V : Y.Modules} {m : ℕ} (W : BundleFlag V m)
    (f : X ⟶ Y) {V' : X.Modules} (e : (pullback f).obj V ≅ V') : BundleFlag V' m where
  obj j := (pullback f).obj (W.obj j)
  incl j := (pullback f).map (W.incl j) ≫ e.hom
  rank j := Chow.HasRank.pullback (W.rank j) f
  mono j := by
    have := W.mono j
    let a := W.incl j
    let S := ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel a)
    have h := shortExact_map_pullback_of_finiteLocallyFree f S hS
      ((isVectorBundle_iff _).mp (W.quotientBundle j))
    have : Mono ((pullback f).map (W.incl j)) := h.mono_f
    infer_instance
  quotientBundle j := by
    have hQ : FinLocFree (cokernel (W.incl j)) :=
      (isVectorBundle_iff _).mp (W.quotientBundle j)
    let d := cokernelCompIsIso e.hom ((pullback f).map (W.incl j)) ≪≫
      (PreservesCokernel.iso (pullback f) (W.incl j)).symm
    apply (isVectorBundle_iff _).mpr
    exact AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.of_iso d.symm
      (h := finLocFree_pullback f _)
  nested i j hij := by
    obtain ⟨k, hk⟩ := W.nested i j hij
    exact ⟨(pullback f).map k, by rw [← Functor.map_comp_assoc, hk]⟩

/-- Base change along a triangle over the base gives a test flag with exactly the requested
comparison of universal inclusions. -/
theorem matchesAlong_baseChange {X Y S : Scheme.{u}} {V : S.Modules} {m : ℕ}
    {p : X ⟶ S} {q : Y ⟶ S} (W : BundleFlag ((pullback q).obj V) m) (f : X ⟶ Y)
    (hf : f ≫ q = p) :
    (W.baseChange f ((pullbackComp f q ≪≫ pullbackCongr hf).app V)).MatchesAlong W f hf := by
  intro j
  exact ⟨Iso.refl _, by simp [baseChange]⟩

end TasepSchubert.Chow.BundleFlag

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory Scheme.Modules

universe u

/-- After changing base, maps into the fibre product classify the original incidence flags
on test schemes over the new base. This compares all tautological inclusions, rather than
only the underlying maps to the two factors. -/
theorem IsIncidenceFlagScheme.baseChange_classifies {S S' Y Y' T : Scheme.{u}} {n m : ℕ}
    {A : ExtractionData n m} {hA : A.Valid} {E : S.Modules} {F : BundleFlag E (n - 1)}
    {p : Y ⟶ S} {q : S' ⟶ S} {u : Y' ⟶ Y} {p' : Y' ⟶ S'} (sq : IsPullback u p' p q)
    {W : BundleFlag ((pullback p).obj (shiftBundle E m)) m}
    (hw : IsIncidenceFlagScheme A hA F p W)
    {W' : BundleFlag ((pullback (p' ≫ q)).obj (shiftBundle E m)) m}
    (hw' : W'.MatchesAlong W u sq.w) (g : T ⟶ S')
    (H : BundleFlag ((pullback (g ≫ q)).obj (shiftBundle E m)) m)
    (hH : IsIncidenceFlag A hA F (g ≫ q) H) :
    ∃! f : T ⟶ Y', ∃ h : f ≫ p' = g,
      H.MatchesAlong W' f (by rw [← Category.assoc, h]) := by
  obtain ⟨l, ⟨hl, hW⟩, huniq⟩ := hw.2 T (g ≫ q) H hH
  change H.MatchesAlong W l hl at hW
  let f := sq.lift l g hl
  have h₁ : f ≫ u = l := sq.lift_fst ..
  have h₂ : f ≫ p' = g := sq.lift_snd ..
  refine ⟨f, ⟨h₂, hw'.of_comp _ ?_⟩, ?_⟩
  · simpa only [h₁] using hW
  · rintro t ⟨ht, htw⟩
    apply sq.hom_ext
    · rw [h₁]
      exact huniq _ ⟨_, htw.comp hw'⟩
    · exact ht.trans h₂.symm

end TasepSchubert.Chow
