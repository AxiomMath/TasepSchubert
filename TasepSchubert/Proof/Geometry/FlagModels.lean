/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.FlagProduct
import TasepSchubert.Proof.Tower.ProjectionProperties
import TasepSchubert.Proof.Tower.EmptyFormula
import TasepSchubert.Bridge.ProjectiveLinesCompare

/-!
# Smooth projective models on the Stacks flag towers

The existence clause of `FlagPositivityInput` supplies the geometric properties of the
representing schemes. Uniqueness of representing objects transfers those properties to the
explicit Stacks towers, with their actual universal subbundles.
-/

public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow FlagInputs Bridge Tower

/-- Two schemes representing the same complete flags are isomorphic over the complex point. -/
theorem flagRepresentations_iso {ι : Type} {N : ℕ} {X Y : Scheme}
    {p : X ⟶ Point} {q : Y ⟶ Point}
    {F : ι → BundleFlag ((Scheme.Modules.pullback p).obj (trivial N)) N}
    {G : ι → BundleFlag ((Scheme.Modules.pullback q).obj (trivial N)) N}
    (hF : RepresentsFlags p F) (hG : RepresentsFlags q G) :
    ∃ (e : X ≅ Y) (h : e.hom ≫ q = p), ∀ a, (F a).MatchesAlong (G a) e.hom h := by
  obtain ⟨f, ⟨hf, hfg⟩, -⟩ := hG.2 X p F hF.1
  obtain ⟨g, ⟨hg, hgf⟩, -⟩ := hF.2 Y q G hG.1
  have id₁ := (hF.2 X p F hF.1).unique
    ⟨by simp only [Category.assoc, hg, hf], fun a =>
      BundleFlag.MatchesAlong.comp (hfg a) (hgf a)⟩
    ⟨Category.id_comp p, fun a => (F a).matchesAlong_id⟩
  have id₂ := (hG.2 Y q G hG.1).unique
    ⟨by simp only [Category.assoc, hf, hg], fun a =>
      BundleFlag.MatchesAlong.comp (hgf a) (hfg a)⟩
    ⟨Category.id_comp q, fun a => (G a).matchesAlong_id⟩
  exact ⟨⟨f, g, id₁, id₂⟩, hf, hfg⟩

/-- Smooth projective integral flag models can be presented on any representing scheme. -/
def flagModelOfRepresents {ι : Type} {N : ℕ} {X : Scheme} {p : X ⟶ Point}
    {F : ι → BundleFlag ((Scheme.Modules.pullback p).obj (trivial N)) N}
    (hF : RepresentsFlags p F) (M : Model ι N) : Model ι N := by
  let e := (flagRepresentations_iso hF M.represents).choose
  have he := (flagRepresentations_iso hF M.represents).choose_spec.choose
  have hcomp : e.hom ≫ M.s = p := he
  have := M.smooth
  refine { X := X, s := p, noetherian := isNoetherian_of_proper e.hom,
           integral := IsIntegral.of_isIso e.inv, smooth := hcomp ▸ inferInstance,
           projective := ?_, flag := F, represents := hF }
  obtain ⟨r, P, t, L, i, j, ht, hj, h⟩ := M.projective
  exact ⟨r, P, t, L, i, e.hom ≫ j, ht, inferInstance, by rw [Category.assoc, h, hcomp]⟩

/-- The explicit flag tower, equipped with the smooth projective flag model data. -/
def oneFlagModel (h : FlagPositivityInput) (N : ℕ) : Model Unit N :=
  flagModelOfRepresents (represents_completeFlagTower N) (h.1 N).choose

/-- The two varying flags on the explicit product of towers. -/
def twoFlagModel (h : FlagPositivityInput) (N : ℕ) : Model Bool N :=
  flagModelOfRepresents (represents_flagProduct N) (h.2.1 N).choose

/-- The projective embedding in a projective space bundle makes the flag model proper. -/
theorem flagModel_isProper {ι : Type} {N : ℕ} (M : Model ι N) : IsProper M.s := by
  obtain ⟨r, P, t, L, i, j, hp, hj, h⟩ := M.projective
  have hr : HasRank (SheafOfModules.free (R := Point.ringCatSheaf) (ULift (Fin (r + 1))))
      (r + 1) := ⟨(SheafOfModules.free.generatingSections _).localGeneratorsData,
        inferInstance, fun _ => ⟨Equiv.ulift⟩⟩
  obtain ⟨ht, -⟩ := projectiveTower_of_lines hp r hr
  exact h ▸ inferInstanceAs (IsProper (j ≫ t))

/-- Choose the negative divisor operators of the successive tautological quotients. -/
theorem exists_tautologicalAction {ι : Type} {N : ℕ} (M : Model ι N) :
    ∃ c, IsTautologicalAction M c := by
  have := M.smooth
  choose L u hL hu using fun a => exists_flag_roots M.s (M.flag a)
  exact ⟨fun a i => -u a i, L, hL, fun a i => by simpa only [neg_neg] using hu a i⟩

end TasepSchubert.Geometry
