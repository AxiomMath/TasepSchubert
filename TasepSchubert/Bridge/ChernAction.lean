/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.ChernPolynomial
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassArbitraryRank.SecondAdamsChernScaling
public import StacksFrontier.AlgebraicGeometry.Chow.RationalIntersection.ChernCharacterVectorBundle
public import TasepSchubert.Bridge.BivariantAction
public import TasepSchubert.Bridge.ChernFamilyComparison
public import TasepSchubert.Bridge.ProjectiveLines
public import TasepSchubert.Defs.EquivariantInputs
import TasepSchubert.Proof.Chow.Cover
import TasepSchubert.Proof.Chow.TowerOperators

/-!
# Chern identities on total Chow groups

For bundles of locally constant rank, use the Chern classes that Stacks glues from the loci of
constant rank. They are bivariant, so their restriction and projection formulas hold on every
test scheme. On the identity test scheme the components act on the project's Chow group.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Bridge

open AlgebraicGeometry CategoryTheory
open Stacks.Chow (ChowSituation chowGroup TotalChowClass totalChernClassOfModule)

universe u

variable (C : ChowSituation.{u}) {X : Scheme.{u}} [IsNoetherian X] (s : X ⟶ C.S)
  [LocallyOfFiniteType s]

/-- Chern operators of a finite locally free module, including modules of nonconstant rank. -/
def moduleChernTotal (E : X.Modules) [FinLocFree E] : ℕ → AddMonoid.End (Chow.Group X) :=
  testCapTotal C s (totalChernClassOfModule C s E) (𝟙 X)

/-- On a constant-rank bundle the operators are the assembled Stacks Chern cap family. -/
theorem moduleChernTotal_of_rank (E : X.Modules) [FinLocFree E] (r : ℕ) [FinLocFreeOfRank E r] :
    moduleChernTotal C s E = gradedCapTotal C s (Stacks.Chow.GenuineChern.chernFamily C s E r) := by
  unfold moduleChernTotal testCapTotal
  rw [Stacks.Chow.totalChernClassOfModule_eq_totalChern C s E r, Stacks.Chow.op_totalChern]
  exact gradedCapTotal_congr C (Category.id_comp s)
    (Stacks.Chow.GenuineChern.chernFamily_heq C (Category.id_comp s)
      ((Scheme.Modules.pullbackId X).app E) rfl)

/-- The Whitney coefficient formula on total Chow homology, with no constant-rank hypothesis. -/
theorem moduleChernTotal_whitney (S : ShortComplex X.Modules) (hs : S.ShortExact)
    [FinLocFree S.X₁] [FinLocFree S.X₂] [FinLocFree S.X₃] (m : ℕ) :
    moduleChernTotal C s S.X₂ m = ∑ i ∈ Finset.range (m + 1),
      moduleChernTotal C s S.X₁ i * moduleChernTotal C s S.X₃ (m - i) := by
  unfold moduleChernTotal testCapTotal
  rw [Stacks.Chow.totalChernClassOfModule_eq_mul_of_shortExact C s S hs,
    TotalChowClass.op_mul, gradedCapTotal_mul]
  refine (Finset.sum_range_reflect _ (m + 1)).symm.trans ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel, show m - (m - i) = i by omega]

/-- Homogeneous Chern operators commute, also for nonconstant ranks. -/
theorem moduleChernTotal_commute (E F : X.Modules) [FinLocFree E] [FinLocFree F] (i j : ℕ) :
    Commute (moduleChernTotal C s E i) (moduleChernTotal C s F j) := by
  change _ * _ = _ * _
  ext a
  change moduleChernTotal C s E i (moduleChernTotal C s F j a) =
    moduleChernTotal C s F j (moduleChernTotal C s E i a)
  induction a using induction_ofChowGroup C (𝟙 X ≫ s) with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | hof k a =>
    simp only [moduleChernTotal, testCapTotal, gradedCapTotal_ofChowGroup]
    apply ofChowGroup_eq_of_heq C _ (by omega)
    have h := TotalChowClass.op_op_heq_of_commute C s
      (TotalChowClass.isHomogeneous_homComponent i (totalChernClassOfModule C s E))
      (TotalChowClass.isHomogeneous_homComponent j (totalChernClassOfModule C s F))
      (Stacks.Chow.commute_homComponent_totalChernClassOfModule C s E F i j) (𝟙 X) k a
    simpa only [TotalChowClass.op_homComponent, Stacks.Chow.homComponent_apply_self] using h

omit [AlgebraicGeometry.IsNoetherian X] in
/-- On a test scheme the pulled-back bundle acts by the original bivariant class. -/
theorem moduleChernTotal_pullback {T : Scheme.{u}} [IsNoetherian T] (f : T ⟶ X)
    [LocallyOfFiniteType f] (E : X.Modules) [FinLocFree E]
    [FinLocFree ((Scheme.Modules.pullback f).obj E)] :
    moduleChernTotal C (f ≫ s) ((Scheme.Modules.pullback f).obj E) =
      testCapTotal C s (totalChernClassOfModule C s E) f := by
  unfold moduleChernTotal
  rw [← Stacks.Chow.res_totalChernClassOfModule C s f rfl E, testCapTotal_res]
  exact gradedCapTotal_congr C (by simp) (TotalChowClass.op_heq_congr _ (Category.id_comp f))

/-- The projection formula for Chern classes of arbitrary rank on total Chow homology. -/
theorem moduleChernTotal_properPush {T : Scheme.{u}} [IsNoetherian T] (f : T ⟶ X) [IsProper f]
    (E : X.Modules) [FinLocFree E] [FinLocFree ((Scheme.Modules.pullback f).obj E)]
    (j : ℕ) (a : Chow.Group T) :
    properPushTotal C s f (moduleChernTotal C (f ≫ s) ((Scheme.Modules.pullback f).obj E) j a) =
      moduleChernTotal C s E j (properPushTotal C s f a) := by
  rw [moduleChernTotal_pullback]
  have h := testCapTotal_properPushTotal C s (totalChernClassOfModule C s E) (𝟙 X) f j a
  simpa only [Category.id_comp, Category.comp_id, moduleChernTotal] using h.symm

/-- Compatibility with flat inverse image on total Chow homology for the canonical Chern family. -/
theorem moduleChernTotal_flatPull {T : Scheme.{u}} [IsNoetherian T] (f : T ⟶ X)
    [LocallyOfFiniteType f] [Flat f] (d : ℕ) (hd : RelativeDimension f d)
    (E : X.Modules) [FinLocFree E] [FinLocFree ((Scheme.Modules.pullback f).obj E)]
    (j : ℕ) (a : Chow.Group X) :
    let pull := totalMap C s (f ≫ s) d fun k =>
      Stacks.Chow.flatPullbackChowOfRelativeDimension C (f ≫ s) s f rfl d hd k
    moduleChernTotal C (f ≫ s) ((Scheme.Modules.pullback f).obj E) j (pull a) =
      pull (moduleChernTotal C s E j a) := by
  dsimp only
  rw [moduleChernTotal_pullback]
  have h := testCapTotal_flatPull C s (totalChernClassOfModule C s E) (𝟙 X) f d hd j a
  have cong (p p' : X ⟶ C.S) [LocallyOfFiniteType p] [LocallyOfFiniteType p']
      (q q' : T ⟶ C.S) [LocallyOfFiniteType q] [LocallyOfFiniteType q']
      (hp : p = p') (hq : q = q') (e : f ≫ p = q) (e' : f ≫ p' = q') :
      totalMap C p q d (fun k => Stacks.Chow.flatPullbackChowOfRelativeDimension C q p f e d hd k) =
      totalMap C p' q' d
        (fun k => Stacks.Chow.flatPullbackChowOfRelativeDimension C q' p' f e' d hd k) := by
    subst hp hq
    rfl
  simpa only [cong (𝟙 X ≫ s) s ((f ≫ 𝟙 X) ≫ s) (f ≫ s) (Category.id_comp s) (by simp)
    (Category.assoc f (𝟙 X) s).symm rfl,
    Category.comp_id, moduleChernTotal] using h

/-- Every witness on a rank partition acts by the canonical Stacks Chern operators. -/
theorem eq_moduleChernTotal_of_isGradedChernAction (K : Type u) [Field K] {Y : Scheme.{u}}
    [IsNoetherian Y] (p : Y ⟶ (Stacks.Chow.fieldChowSituation K).S) [LocallyOfFiniteType p]
    {E : Y.Modules} {A : ℕ → AddMonoid.End (Chow.Group Y)}
    (h : Chow.IsGradedChernAction p E A) :
    letI := (isVectorBundle_iff E).mp h.1
    A = moduleChernTotal (Stacks.Chow.fieldChowSituation K) p E := by
  let := (isVectorBundle_iff E).mp h.1
  obtain ⟨m, Z, i, hcov, hloc⟩ := h.2
  choose hN hclosed hopen r D inc hD hi hinter using hloc
  funext j
  apply Chow.hom_ext_closedCover p i (fun x => (hcov x).exists) inc hi
  intro t a
  have hRank : FinLocFreeOfRank ((Scheme.Modules.pullback (i t)).obj E) (r t) :=
    (hasRank_iff _ _).mp (((hD t).choose_spec.1 0).1)
  have := finLocFree_of_rank hRank
  let C := Stacks.Chow.fieldChowSituation K
  have hcmp := eq_chernTotal_of_isChernFamily K (i t ≫ p) (hD t)
  have hi' := (hi t).unique (isProperPushforwardOperator_properPushTotal (i t) K p)
  refine (hinter t j a).trans ?_
  change inc t ((D t j) a) = moduleChernTotal C p E j (inc t a)
  rw [hi', hcmp]
  have he : moduleChernTotal C (i t ≫ p) ((Scheme.Modules.pullback (i t)).obj E) =
      chernTotal C (i t ≫ p) ((Scheme.Modules.pullback (i t)).obj E) (r t) :=
    moduleChernTotal_of_rank C (i t ≫ p) _ _
  simpa only [he] using moduleChernTotal_properPush C p (i t) E j a

end TasepSchubert.Bridge
