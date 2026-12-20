/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.IncidencePush
public import TasepSchubert.Proof.Geometry.FlagIncidenceTower
public import TasepSchubert.Proof.Tower.Effective
import TasepSchubert.Bridge.ChernFamilyComparison
import TasepSchubert.Bridge.ProperPushforward
import TasepSchubert.Proof.Chow.TowerOperators
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# The two-flag incidence pushforward

For the quotient weight, the fundamental class pulled to the tower is effective; the top
Chern class of the generated incidence dual and proper pushforward preserve effectivity.
Here the same class is computed by Lemma 4.2 in the two prescribed root alphabets.
-/

public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow Tower Bridge MvPolynomial FlagInputs AffineGeometry
open CategoryTheory.Limits hiding pullback
open Scheme.Modules (pullback)
open Stacks.Chow (fieldChowSituation)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf isFiniteLocallyFreeOfRank_dualSheaf)

/-- Pulling back an embedded flag pulls back its quotient lines, including along a map
that is not flat. -/
theorem flagLines_baseChange {S Y : Scheme} {T : S.Modules} {r : ℕ} (p : Y ⟶ S)
    (U : BundleFlag T r) (M : Fin r → S.Modules) (hM : IsLineQuotientFamily U M) :
    IsLineQuotientFamily (U.baseChange p (Iso.refl _)) (fun i => (pullback p).obj (M i)) := by
  intro i
  obtain ⟨a, ha, ⟨e⟩⟩ := hM i
  refine ⟨(pullback p).map a, ?_, ⟨(PreservesCokernel.iso (pullback p) a).symm ≪≫
    (pullback p).mapIso e⟩⟩
  change _ ≫ (pullback p).map (U.incl _) ≫ 𝟙 _ = (pullback p).map (U.incl _) ≫ 𝟙 _
  simp only [Category.comp_id, ← Functor.map_comp, ha]

/-- The class of an integral closed subscheme is effective with multiplicity one. -/
theorem effective_subvarietyClass {Z X : Scheme} [IsIntegral Z] [IsNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] : IsEffective (subvarietyClass i) := by
  classical
  refine ⟨_, ?_, rfl⟩
  intro x
  simp only [Function.locallyFinsuppWithin.single_apply]
  split <;> simp

/-- The inverse image of the base fundamental class in a tower is effective. -/
theorem effective_pull_fundamental {Y S : Scheme} [IsIntegral S] [IsNoetherian S]
    [IsNoetherian Y] (p : Y ⟶ S) {pull : Chow.Group S →+ Chow.Group Y}
    (hp : IsIntegralPreimagePullback p pull) : IsEffective (pull (fundamental S)) := by
  obtain ⟨hZ, h⟩ := hp S (𝟙 S)
  rw [fundamental, h]
  exact effective_subvarietyClass _

/-- Applying a globally generated dual's canonical top Chern operator preserves effectivity,
by the supplied degeneracy-locus input used in Lemma 4.3. -/
theorem dualTopChern_effective (hd : ChernDegeneracyInput.{0})
    {Y : Scheme} [IsNoetherian Y] (t : Y ⟶ Point) [LocallyOfFiniteType t]
    {E : Y.Modules} {r : ℕ} (hr : HasRank E r) (hg : IsGloballyGenerated (dualSheaf E))
    {a : Chow.Group Y} (ha : IsEffective a) : IsEffective (dualTopChern t E r hr a) := by
  have : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let := (hasRank_iff _ _).mp hr
  let h := isFiniteLocallyFreeOfRank_dualSheaf E r (inferInstance : FinLocFreeOfRank E r)
  exact hd.isEffective t ((hasRank_iff _ _).mpr h) hg
    (isChernFamily_chernTotal ℂ t (dualSheaf E) r) le_rfl ha

/-- The row and tower variables in the canonical evaluation act by their geometric roots. -/
private theorem incidenceEval_row {Y : Scheme} [IsNoetherian Y] (t : Y ⟶ Point)
    [LocallyOfFiniteType t] {r m : ℕ} (M : Fin r → Y.Modules) (L : Fin m → Y.Modules)
    (hM : ∀ i, HasRank (M i) 1) (hL : ∀ j, HasRank (L j) 1) (i : Fin r) :
    letI := invertible_of_hasRank (hM i)
    incidenceRootEval t M L hM hL (C (xVar (i.val + 1))) =
      -firstChernTotal (fieldChowSituation ℂ) t (M i) := by
  simp only [incidenceRootEval, rowMoveCoordinates, RingHom.comp_apply, eval₂Hom_C, xVar,
    eval₂Hom_X', Sum.elim_inl, Nat.add_sub_cancel, i.isLt, Nat.zero_lt_succ, and_self, dite_true]
  exact dualRootEval_X t _ _ (Sum.inl i)

private theorem incidenceEval_col {Y : Scheme} [IsNoetherian Y] (t : Y ⟶ Point)
    [LocallyOfFiniteType t] {r m : ℕ} (M : Fin r → Y.Modules) (L : Fin m → Y.Modules)
    (hM : ∀ i, HasRank (M i) 1) (hL : ∀ j, HasRank (L j) 1) (j : Fin m) :
    letI := invertible_of_hasRank (hL j)
    incidenceRootEval t M L hM hL (X j) = -firstChernTotal (fieldChowSituation ℂ) t (L j) := by
  simp only [incidenceRootEval, rowMoveCoordinates, RingHom.comp_apply, eval₂Hom_X']
  exact dualRootEval_X t _ _ (Sum.inr j)

/-- The residue polynomial represents an effective class on the base: compute the same
pushforward using the generated incidence dual, and using the individual tower moments. -/
theorem matrixResidue_effective_of_generated (hd : ChernDegeneracyInput.{0})
    {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid) {S Y : Scheme}
    [IsNoetherian S] [IsIntegral S] [IsNoetherian Y] (s : S ⟶ Point) [LocallyOfFiniteType s]
    (p : Y ⟶ S) [IsProper p] {T : S.Modules} {V : Y.Modules}
    (U : BundleFlag T (n - 1)) (W : BundleFlag V m)
    (hT : IsVectorBundle ((pullback p).obj T))
    (M : Fin (n - 1) → S.Modules) (hM : IsLineQuotientFamily U M)
    (L : Fin m → Y.Modules) (hL : IsLineQuotientFamily W L)
    (v : MvPolynomial (MatrixBasis n) ℤ →+* AddMonoid.End (Chow.Group S))
    (z : Fin m → AddMonoid.End (Chow.Group Y))
    (hx : ∀ i, IsFirstChernOperator (M i) (-v (X (.inl i))))
    (hz : ∀ j, IsFirstChernOperator (L j) (-z j))
    (pull : Chow.Group S →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group S)
    (hp : IsIntegralPreimagePullback p pull) (hs : IsProperPushforwardOperator s p push)
    (hm : ∀ g : (Fin m →₀ ℕ) →₀ Chow.Group S,
      push (g.sum fun a b => orderedPowers z a (pull b)) =
        g.sum fun a b => evalOperators (fun i => v (X (.inr i))) (towerResidue A hA a) b)
    (hgen : IsGloballyGenerated (dualSheaf
      (incidenceSum (U.baseChange p (Iso.refl _)) W hT (incidenceRankIndex A) (Fin.last m) :
        Y.Modules))) : IsEffective (v (matrixResidue A hA) (fundamental S)) := by
  let t := p ≫ s
  let M' i := (pullback p).obj (M i)
  let U' := U.baseChange p (Iso.refl _)
  have hM' := flagLines_baseChange p U M hM
  let hr i := (bundleFlag_line_step U' hM' i).1
  let hl j := (bundleFlag_line_step W hL j).1
  let u := incidenceRootEval t M' L hr hl
  have Hrow (i : Fin (n - 1)) (a : Chow.Group Y) :
      push (u (C (xVar (i.val + 1))) a) = v (X (.inl i)) (push a) := by
    let := invertible_of_hasRank (hx i).1
    have h := eq_firstChernTotal ℂ s _ (hx i)
    have hi : v (X (.inl i)) = -firstChernTotal (fieldChowSituation ℂ) s (M i) :=
      neg_eq_iff_eq_neg.mp h
    rw [hi, hs.unique (isProperPushforwardOperator_properPushTotal p ℂ s)]
    change properPushTotal _ _ _ (incidenceRootEval t M' L hr hl _ a) = _
    rw [incidenceEval_row]
    exact lineRoot_properPushTotal ℂ s p (M i) (hx i).1 a
  have Hz (j : Fin m) : u (X j) = z j := by
    let := invertible_of_hasRank (hl j)
    exact (incidenceEval_col t M' L hr hl j).trans
      (neg_eq_iff_eq_neg.mp (eq_firstChernTotal ℂ t _ (hz j))).symm
  have H := push_B_eq_matrixResidue A hA u v pull push Hrow (by simpa only [Hz] using hm)
    (fundamental S)
  rw [← H]
  apply hs.isEffective s p
  have hB := incidenceSum_topClass t A hA U' W hT M' hM' L hL
  change IsEffective (incidenceRootEval t M' L hr hl _ (pull (fundamental S)))
  rw [← hB]
  exact dualTopChern_effective hd t _ hgen (effective_pull_fundamental p hp)

end TasepSchubert.Geometry
