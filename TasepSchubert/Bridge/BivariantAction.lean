/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.IdentityRuleNaturality
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.TotalClass
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.TotalClassRestriction
public import TasepSchubert.Bridge.GradedCap
public import TasepSchubert.Bridge.ProperPushforward

/-!
# Bivariant classes acting on total Chow homology

The component of a bivariant class on a test scheme acts on the total group by applying its
identity cap rule in every degree. Its compatibility with proper pushforward and flat pullback
therefore follows from the corresponding Stacks axioms on homogeneous cycles.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory
open Stacks.Chow (ChowSituation chowGroup TotalChowClass GradedCapFamily)

universe u

variable (C : ChowSituation.{u}) {X : Scheme.{u}} (s : X ⟶ C.S) [LocallyOfFiniteType s]

/-- The action of a total Chow cohomology class, coefficient by coefficient, on a test scheme. -/
def testCapTotal (c : TotalChowClass C s) {T : Scheme.{u}} [IsNoetherian T] (g : T ⟶ X)
    [LocallyOfFiniteType g] (j : ℕ) : AddMonoid.End (Chow.Group T) :=
  gradedCapTotal C (g ≫ s) (c.op g) j

/-- Equal structure maps and heterogeneously equal graded cap families give equal total maps. -/
theorem gradedCapTotal_congr {T : Scheme.{u}} [IsNoetherian T] {p q : T ⟶ C.S}
    [LocallyOfFiniteType p] [LocallyOfFiniteType q] (h : p = q)
    {A : GradedCapFamily (chowGroup C p)} {B : GradedCapFamily (chowGroup C q)} (hab : A ≍ B) :
    gradedCapTotal C p A = gradedCapTotal C q B := by
  subst h
  rw [eq_of_heq hab]

/-- Restricting the bivariant class amounts to composing the test map. -/
theorem testCapTotal_res (c : TotalChowClass C s) {T W : Scheme.{u}} [IsNoetherian W]
    (h : T ⟶ X) [LocallyOfFiniteType h] (g : W ⟶ T) [LocallyOfFiniteType g] :
    testCapTotal C (h ≫ s) (TotalChowClass.res h rfl c) g = testCapTotal C s c (g ≫ h) :=
  gradedCapTotal_congr C (Category.assoc g h s).symm (TotalChowClass.op_res h rfl c g)

/-- Projection formula on total Chow homology, at every proper morphism of test schemes. -/
theorem testCapTotal_properPushTotal (c : TotalChowClass C s) {T W : Scheme.{u}}
    [IsNoetherian T] [IsNoetherian W] (g : T ⟶ X) [LocallyOfFiniteType g] (f : W ⟶ T)
    [IsProper f] (j : ℕ) (a : Chow.Group W) :
    testCapTotal C s c g j (properPushTotal C (g ≫ s) f a) =
      properPushTotal C (g ≫ s) f (testCapTotal C s c (f ≫ g) j a) := by
  induction a using induction_ofChowGroup C ((f ≫ g) ≫ s) with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | hof k a =>
    unfold testCapTotal
    rw [properPushTotal_ofChowGroup_over C (g ≫ s) f _ (Category.assoc f g s).symm,
      gradedCapTotal_ofChowGroup, gradedCapTotal_ofChowGroup,
      properPushTotal_ofChowGroup_over C (g ≫ s) f _ (Category.assoc f g s).symm]
    exact congrArg _ ((c j).idRule_properNaturality C s _ g f k _ _ a)

/-- Graded classes identified by a degree equality have the same total class. -/
theorem ofChowGroup_eq_of_heq {T : Scheme.{u}} [IsNoetherian T] (t : T ⟶ C.S)
    [LocallyOfFiniteType t] {k l : ℤ} (hk : k = l) {a : chowGroup C t k} {b : chowGroup C t l}
    (h : a ≍ b) : ofChowGroup C t k a = ofChowGroup C t l b := by
  subst hk
  rw [eq_of_heq h]

/-- Flat naturality on total Chow homology, at every equidimensional flat test map. -/
theorem testCapTotal_flatPull (c : TotalChowClass C s) {T W : Scheme.{u}}
    [IsNoetherian T] [IsNoetherian W] (g : T ⟶ X) [LocallyOfFiniteType g] (f : W ⟶ T)
    [LocallyOfFiniteType f] [Flat f] (d : ℕ) (hd : RelativeDimension f d) (j : ℕ)
    (a : Chow.Group T) :
    let pull := totalMap C (g ≫ s) ((f ≫ g) ≫ s) d fun k =>
      Stacks.Chow.flatPullbackChowOfRelativeDimension C ((f ≫ g) ≫ s) (g ≫ s) f
        (Category.assoc f g s).symm d hd k
    testCapTotal C s c (f ≫ g) j (pull a) = pull (testCapTotal C s c g j a) := by
  intro pull
  induction a using induction_ofChowGroup C (g ≫ s) with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | hof k a =>
    dsimp only [pull, testCapTotal]
    rw [totalMap_ofChowGroup, gradedCapTotal_ofChowGroup, gradedCapTotal_ofChowGroup,
      totalMap_ofChowGroup]
    exact ofChowGroup_eq_of_heq C _ (by omega) ((c j).idRule_flatNaturality C s _ g f d hd k _ _ a)

end TasepSchubert.Bridge
