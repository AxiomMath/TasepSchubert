/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Basic.Complex.Basic
public import TasepSchubert.Attr
public import TasepSchubert.Defs.Chow

/-!
# Projective bundle inputs from Fulton

The tautological bundle parametrizes lines, not quotients. Its dual has first Chern
operator `-c`. The Segre operators account for the powers at and above the relative dimension.
-/

@[expose] public section

namespace TasepSchubert

open AlgebraicGeometry CategoryTheory Chow

/-- Fulton, §3.1: existence and geometric properties of the projective bundle of lines. -/
@[tasep_schubert "thm_ext_projective_lines"]
def ProjectiveLinesInput : Prop :=
  ∀ {S : Scheme.{0}} [IsNoetherian S] (E : S.Modules) (r : ℕ), 0 < r → HasRank E r →
    ∃ (P : Scheme) (_ : IsNoetherian P) (p : P ⟶ S) (L : P.Modules)
      (i : L ⟶ (Scheme.Modules.pullback p).obj E),
      IsProjectiveBundleOfLines p E i ∧ IsProper p ∧ Flat p

/-- Fulton, §§3.1–3.2: the hyperplane basis and all powers in the pushforward formula. -/
@[tasep_schubert "thm_ext_projective_formula"]
def ProjectiveFormulaInput : Prop :=
  ∀ {S P : Scheme.{0}} [IsNoetherian S] [IsNoetherian P]
    (s : S ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType s] [IsSeparated s]
    (p : P ⟶ S) (E : S.Modules) (L : P.Modules)
    (i : L ⟶ (Scheme.Modules.pullback p).obj E), IsProjectiveBundleOfLines p E i →
    ∀ r : ℕ, 0 < r → HasRank E r →
      ∃ (_ : IsProper p) (c : AddMonoid.End (Chow.Group P))
        (C seg : ℕ → AddMonoid.End (Chow.Group S))
        (pull : Chow.Group S →+ Chow.Group P) (push : Chow.Group P →+ Chow.Group S),
        Flat p ∧ IsFirstChernOperator L c ∧ IsIntegralPreimagePullback p pull ∧
          IsProperPushforwardOperator s p push ∧ (∀ q, IsSegreOperator s E r q (seg q)) ∧
          AreInverseChernSegre C seg ∧
          (∀ a : Chow.Group P, ∃! v : Fin r → Chow.Group S,
            (∑ k : Fin r, ((-c) ^ k.val) (pull (v k))) = a) ∧
          (∀ (a : Chow.Group S) (k : ℕ), k < r - 1 → push (((-c) ^ k) (pull a)) = 0) ∧
          ∀ (a : Chow.Group S) (q : ℕ), push (((-c) ^ (r - 1 + q)) (pull a)) = seg q a

end TasepSchubert
