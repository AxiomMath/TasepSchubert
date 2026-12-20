/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.FlagRepresentation
public import TasepSchubert.Proof.Tower.FlagBaseChange
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The two varying flags

The base of Section 4.4 is the fibre product of the two complete flag towers over the
complex point. Its functor of points classifies pairs of flags on the same test scheme.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow FlagInputs
open CategoryTheory.Limits

/-- The two-factor base over the complex point. -/
abbrev flagProduct (N : ℕ) : Scheme := pullback (completeFlagTower N).2 (completeFlagTower N).2

/-- The projection to the selected complete flag. -/
def flagProductProjection (N : ℕ) : Bool → (flagProduct N ⟶ (completeFlagTower N).1)
  | false => pullback.fst _ _
  | true => pullback.snd _ _

/-- The structure map to the complex point. -/
abbrev flagProductBase (N : ℕ) := flagProductProjection N false ≫ (completeFlagTower N).2

/-- Both flags live over the same point. -/
theorem flagProductProjection_over (N : ℕ) (a : Bool) :
    flagProductProjection N a ≫ (completeFlagTower N).2 = flagProductBase N := by
  cases a
  · rfl
  · exact (pullback.condition).symm

/-- The two tautological flags with their ambient bundles identified over the base. -/
def productFlag (N : ℕ) (a : Bool) :
    BundleFlag ((Scheme.Modules.pullback (flagProductBase N)).obj (trivial N)) N :=
  (tautologicalCompleteFlag N).baseChange (flagProductProjection N a)
    ((Scheme.Modules.pullbackComp _ _ ≪≫
      Scheme.Modules.pullbackCongr (flagProductProjection_over N a)).app _)

/-- Each tautological flag on the product is pulled back from its own factor. -/
theorem productFlag_matches (N : ℕ) (a : Bool) :
    (productFlag N a).MatchesAlong (tautologicalCompleteFlag N) (flagProductProjection N a)
      (flagProductProjection_over N a) :=
  BundleFlag.matchesAlong_baseChange _ _ _

/-- The two Stacks flag towers together represent the product flag model of Section 4.4. -/
theorem represents_flagProduct (N : ℕ) : RepresentsFlags (flagProductBase N) (productFlag N) := by
  have ht := represents_completeFlagTower N
  constructor
  · intro a
    have := isIso_tautological_last N
    change IsIso ((Scheme.Modules.pullback _).map ((tautologicalCompleteFlag N).incl _) ≫ _)
    apply IsIso.comp_isIso
  · intro T t G hG
    have single (a : Bool) := ht.2 T t (fun _ => G a) (fun _ => hG a)
    choose g hg uniq using single
    choose h hc using hg
    have hs (a : Bool) : (G a).MatchesAlong (tautologicalCompleteFlag N) (g a) (h a) := hc a ()
    let f : T ⟶ flagProduct N := pullback.lift (g false) (g true) ((h false).trans (h true).symm)
    have fac (a : Bool) : f ≫ flagProductProjection N a = g a := by
      cases a <;> simp [f, flagProductProjection]
    have hf : f ≫ flagProductBase N = t := by rw [flagProductBase, ← Category.assoc, fac, h]
    refine ⟨f, ⟨hf, fun a =>
      BundleFlag.MatchesAlong.of_comp hf (productFlag_matches N a) ?_⟩, ?_⟩
    · simpa only [fac] using hs a
    · rintro k ⟨hkt, hk⟩
      have eqp (a : Bool) : k ≫ flagProductProjection N a = g a := by
        apply uniq a
        have hka : k ≫ flagProductProjection N a ≫ (completeFlagTower N).2 = t := by
          rw [flagProductProjection_over, hkt]
        refine ⟨(Category.assoc ..).trans hka, fun _ => ?_⟩
        exact BundleFlag.MatchesAlong.comp (hk a) (productFlag_matches N a)
      apply pullback.hom_ext
      · exact (eqp false).trans (fac false).symm
      · exact (eqp true).trans (fac true).symm

end TasepSchubert.Geometry
