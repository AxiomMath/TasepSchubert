/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Bridge.ChernAction
public import TasepSchubert.Bridge.ChernIdentities
public import TasepSchubert.Bridge.ChernTwists
public import TasepSchubert.Bridge.ProperPushforward
public import TasepSchubert.Bridge.Segre
public import TasepSchubert.Proof.Tower.ConstantChern
public import TasepSchubert.Proof.Tower.Construction
public import TasepSchubert.Proof.Tower.StepMoment
public import TasepSchubert.Proof.Tower.WhitneyRatio
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.RingTheory.PowerSeries.Inverse
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CokernelComp
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.InvertibleCap
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Kernel
import TasepSchubert.Proof.Chow.SegreComparison

/-!
# The geometric moment at one stage of the incidence tower

The two short exact sequences of the ambient bound give the Segre series of its quotient.
The projective bundle formula extracts its coefficient, which is the single-column residue.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Chow PowerSeries Bridge
open Stacks.Chow (fieldChowSituation)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)

universe u

section Series

variable (K : Type u) [Field K] {X : Scheme.{u}} [IsNoetherian X]
  (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s]

/-- The Chern power series of a fixed-rank bundle on total Chow homology. -/
def bundleChernSeries (E : X.Modules) (r : ℕ) (h : HasRank E r) :
    PowerSeries (AddMonoid.End (Chow.Group X)) :=
  letI := (hasRank_iff E r).mp h
  PowerSeries.mk (chernTotal (fieldChowSituation K) s E r)

/-- A rank-zero bundle has Chern series one. -/
theorem bundleChernSeries_rank_zero (E : X.Modules) (h : HasRank E 0) :
    bundleChernSeries K s E 0 h = 1 := by
  let := (hasRank_iff E 0).mp h
  ext1 k
  cases k with
  | zero => simp [bundleChernSeries, chernTotal_zero]
  | succ k => simp [bundleChernSeries, chernTotal_of_gt _ _ _ _ (Nat.succ_pos k)]

/-- Chern series of a line, with the tower's dual-root sign. -/
theorem bundleChernSeries_line (L : X.Modules) (h : HasRank L 1) :
    letI := invertible_of_hasRank h
    bundleChernSeries K s L 1 h =
      1 - PowerSeries.C (-firstChernTotal (fieldChowSituation K) s L) * PowerSeries.X := by
  let := invertible_of_hasRank h
  let := (hasRank_iff L 1).mp h
  ext1 k
  rw [bundleChernSeries, PowerSeries.coeff_mk, map_sub, ← pow_one PowerSeries.X,
    PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_one]
  cases k with
  | zero => simp [chernTotal_zero]
  | succ k =>
    cases k with
    | zero => simp [chernTotal_one_of_line]
    | succ k => simp [chernTotal_of_gt _ _ _ _ (by omega : 1 < k + 2)]

/-- Chern series multiply along a short exact sequence of fixed-rank bundles. -/
theorem bundleChernSeries_whitney (S : ShortComplex X.Modules) (hS : S.ShortExact)
    {r₁ r₂ r₃ : ℕ} (h₁ : HasRank S.X₁ r₁) (h₂ : HasRank S.X₂ r₂)
    (h₃ : HasRank S.X₃ r₃) :
    bundleChernSeries K s S.X₂ r₂ h₂ =
      bundleChernSeries K s S.X₁ r₁ h₁ * bundleChernSeries K s S.X₃ r₃ h₃ := by
  let := (hasRank_iff S.X₁ r₁).mp h₁
  let := (hasRank_iff S.X₂ r₂).mp h₂
  let := (hasRank_iff S.X₃ r₃).mp h₃
  ext1 k
  rw [bundleChernSeries, bundleChernSeries, bundleChernSeries, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]
  exact (chernIdentitiesInput s).2.2.2 S _ _ _ hS
    (gradedChernAction_of_family (isChernFamily_chernTotal K s _ r₁))
    (gradedChernAction_of_family (isChernFamily_chernTotal K s _ r₂))
    (gradedChernAction_of_family (isChernFamily_chernTotal K s _ r₃)) k

end Series

/-- The projective bundle formula for a single line choice, using the concrete push and pull.
The returned Segre operators satisfy the inverse identity for the canonical Chern family. -/
theorem projective_stage_moment {X P : Scheme} [IsNoetherian X] [IsNoetherian P]
    (s : X ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType s]
    (p : P ⟶ X) [IsProper p] [Smooth p] (f : ℕ) (hd : RelativeDimension p f)
    {Q : X.Modules} {L : P.Modules} {i : L ⟶ (Scheme.Modules.pullback p).obj Q}
    (hp : IsProjectiveBundleOfLines p Q i) (hQ : HasRank Q (f + 1)) :
    letI := invertible_of_hasRank hp.2.1.2.1
    let C := fieldChowSituation ℂ
    letI := (hasRank_iff Q (f + 1)).mp hQ
    ∃ seg : ℕ → AddMonoid.End (Chow.Group X),
      AreInverseChernSegre (chernTotal C s Q (f + 1)) seg ∧
      ∀ a (ξ : Chow.Group X), properPushTotal C s p
          (((-firstChernTotal C (p ≫ s) L) ^ a) (pullTotal C s p f hd ξ)) =
        if f ≤ a then seg (a - f) ξ else 0 := by
  let C := fieldChowSituation ℂ
  let := invertible_of_hasRank hp.2.1.2.1
  let := (hasRank_iff Q (f + 1)).mp hQ
  obtain ⟨_, _, _, ht⟩ := projectiveTower_of_lines hp f hQ
  obtain ⟨seg, hseg, hinv⟩ := isChernFamily_chernTotal ℂ s Q (f + 1)
  refine ⟨seg, hinv, fun a ξ => ?_⟩
  by_cases ha : f ≤ a
  · rw [ite_eq_left ha, (hseg (a - f)).unique
        (isSegreOperator_segreFromLines ℂ s p f hd hp hQ ht (a - f))]
    change _ = properPushTotal C s p
      (((-firstChernTotal C (p ≫ s) L) ^ (f + (a - f))) (pullTotal C s p f hd ξ))
    rw [Nat.add_sub_of_le ha]
  · rw [ite_eq_right ha, ← firstChernTotal_dual C (p ≫ s) L]
    exact pushTotal_pow_pullTotal_of_lt C s p f hd (dualSheaf L) a (Nat.lt_of_not_ge ha) ξ

/-- The exact sequences of a filtration, with its modules indexed by their ranks. -/
structure MomentFiltration (X : Scheme.{u}) (r : ℕ) where
  /-- The members of the filtration. -/
  obj : Fin (r + 1) → X.Modules
  /-- The successive quotient lines. -/
  line : Fin r → X.Modules
  /-- Each member has the indicated rank. -/
  rank : ∀ i, HasRank (obj i) i.val
  /-- The successive quotients have rank one. -/
  lineRank : ∀ i, HasRank (line i) 1
  /-- Inclusion and quotient maps exhibit the successive extensions. -/
  exactStep : ∀ i, ∃ (a : obj i.castSucc ⟶ obj i.succ) (b : obj i.succ ⟶ line i)
    (w : a ≫ b = 0), (ShortComplex.mk a b w).ShortExact

/-- The initial segment of a filtration has the same bundles and lines in the retained ranks. -/
def MomentFiltration.take {X : Scheme.{u}} {r : ℕ} (F : MomentFiltration X r)
    (k : ℕ) (hk : k ≤ r) : MomentFiltration X k where
  obj i := F.obj (i.castLE (Nat.succ_le_succ hk))
  line i := F.line (i.castLE hk)
  rank i := F.rank (i.castLE (Nat.succ_le_succ hk))
  lineRank i := F.lineRank (i.castLE hk)
  exactStep i := F.exactStep (i.castLE hk)

/-- A specified successive quotient of a bundle flag is a line and gives an exact extension. -/
theorem bundleFlag_line_step {X : Scheme.{u}} {V : X.Modules} {r : ℕ}
    (F : BundleFlag V r) {L : Fin r → X.Modules} (hL : IsLineQuotientFamily F L) (i : Fin r) :
    HasRank (L i) 1 ∧ ∃ (a : F.obj i.castSucc ⟶ F.obj i.succ) (b : F.obj i.succ ⟶ L i)
      (w : a ≫ b = 0), (ShortComplex.mk a b w).ShortExact := by
  obtain ⟨a, ha, ⟨e⟩⟩ := hL i
  have := F.mono i.castSucc
  have := F.mono i.succ
  have : Mono a := mono_of_mono_fac ha
  have hC : FinLocFree (cokernel (a ≫ F.incl i.succ)) := by
    rw [ha]
    exact (isVectorBundle_iff _).mp (F.quotientBundle i.castSucc)
  have hD := (isVectorBundle_iff _).mp (F.quotientBundle i.succ)
  have h := Stacks.FiniteLocallyFree.isFiniteLocallyFree_X₁_of_shortExact _
    (Stacks.Chow.GenuineChern.shortExact_cokernelCompSequence a (F.incl i.succ)) hC hD
  have hl := (isLineSubbundle_quotientLine a (F.incl i.succ) (F.rank i.castSucc) (F.rank i.succ)
    ((isVectorBundle_iff _).mpr h) (F.quotientBundle i.succ)).2.1
  refine ⟨(hasRank_iff _ _).mpr (AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso
    e ((hasRank_iff _ _).mp hl)), a, cokernel.π a ≫ e.hom, by simp, ?_⟩
  let S := ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  have hS : S.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel a)
  let T := ShortComplex.mk a (cokernel.π a ≫ e.hom) (by simp)
  let e' : S ≅ T := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp [S, T])
    (by simp [S, T])
  exact ShortComplex.shortExact_of_iso e' hS

/-- Use the actual successive line quotients of a complete or partial bundle flag. -/
def MomentFiltration.ofBundleFlag {X : Scheme.{u}} {V : X.Modules} {r : ℕ}
    (F : BundleFlag V r) (L : Fin r → X.Modules) (hL : IsLineQuotientFamily F L) :
    MomentFiltration X r where
  obj := F.obj
  line := L
  rank := F.rank
  lineRank i := (bundleFlag_line_step F hL i).1
  exactStep i := (bundleFlag_line_step F hL i).2

/-- A flat inverse image of the filtration uses the pulled-back bundles and quotient lines. -/
def MomentFiltration.pullback {X Y : Scheme.{u}} (p : Y ⟶ X) [Flat p] {r : ℕ}
    (F : MomentFiltration X r) : MomentFiltration Y r where
  obj i := (Scheme.Modules.pullback p).obj (F.obj i)
  line i := (Scheme.Modules.pullback p).obj (F.line i)
  rank i := by
    let := (hasRank_iff _ _).mp (F.rank i)
    exact (hasRank_iff _ _).mpr
      (Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_pullback p (F.obj i) i.val)
  lineRank i := by
    let := (hasRank_iff _ _).mp (F.lineRank i)
    exact (hasRank_iff _ _).mpr
      (Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_pullback p (F.line i) 1)
  exactStep i := by
    obtain ⟨a, b, w, h⟩ := F.exactStep i
    exact ⟨_, _, _, Stacks.Chow.GenuineChern.shortExact_map_pullback p _ h⟩

/-- Integer polynomials in commuting operators can be evaluated in their commutative subring. -/
def evalCommutingOperators {ι : Type*} {B : Type*} [Ring B] (c : ι → B)
    (hc : ∀ i j, Commute (c i) (c j)) : MvPolynomial ι ℤ →+* B :=
  let S := Subring.closure (Set.range c)
  letI : IsMulCommutative S := Subring.isMulCommutative_closure (by
    rintro x ⟨i, rfl⟩ y ⟨j, rfl⟩ _
    exact hc i j)
  letI : CommRing S := IsMulCommutative.instCommRing
  S.subtype.comp (MvPolynomial.eval₂Hom (Int.castRingHom S)
    (fun i => (⟨c i, Subring.subset_closure (Set.mem_range_self i)⟩ : S)))

/-- The evaluation homomorphism sends each variable to its prescribed operator. -/
@[simp] theorem evalCommutingOperators_X {ι B : Type*} [Ring B] (c : ι → B)
    (hc : ∀ i j, Commute (c i) (c j)) (i : ι) :
    evalCommutingOperators c hc (MvPolynomial.X i) = c i := by
  simp [evalCommutingOperators]

/-- Commutative evaluation agrees with the specified ordered-monomial evaluation. -/
theorem evalCommutingOperators_eq_evalOperators {X : Scheme.{u}} [IsNoetherian X] {r : ℕ}
    (c : Fin r → AddMonoid.End (Chow.Group X)) (hc : ∀ i j, Commute (c i) (c j))
    (q : MvPolynomial (Fin r) ℤ) :
    evalCommutingOperators c hc q = evalOperators c q := by
  classical
  unfold evalOperators
  conv_lhs => rw [MvPolynomial.as_sum q, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let S := Subring.closure (Set.range c)
  let : IsMulCommutative S := Subring.isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hc i j)
  let : CommRing S := IsMulCommutative.instCommRing
  let z (i : Fin r) : S := ⟨c i, Subring.subset_closure (Set.mem_range_self i)⟩
  change S.subtype (MvPolynomial.eval₂Hom (Int.castRingHom S) z
    (MvPolynomial.monomial a (q.coeff a))) = _
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (z i)),
    ← List.prod_ofFn, map_mul]
  change S.subtype (↑(q.coeff a) : S) * S.subtype (List.ofFn fun i => z i ^ a i).prod = _
  rw [map_intCast, ← zsmul_eq_mul, orderedPowers, map_list_prod, List.map_ofFn]
  congr 2

/-- Negative first Chern operators of lines commute, including lines from different flags. -/
theorem lineRoots_commute (K : Type u) [Field K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s] (L M : X.Modules)
    [Invertible L] [Invertible M] [FinLocFreeOfRank L 1] [FinLocFreeOfRank M 1] :
    Commute (-firstChernTotal (fieldChowSituation K) s L)
      (-firstChernTotal (fieldChowSituation K) s M) := by
  rw [← chernTotal_one_of_line _ _ L, ← chernTotal_one_of_line _ _ M]
  apply Commute.neg_left (Commute.neg_right ?_)
  exact (chernIdentitiesInput s).1 L M _ _
    (gradedChernAction_of_family (isChernFamily_chernTotal K s L 1))
    (gradedChernAction_of_family (isChernFamily_chernTotal K s M 1)) 1 1

/-- The canonical total divisor operators of isomorphic line bundles agree. -/
theorem firstChernTotal_line_iso (K : Type u) [Field K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s] {L M : X.Modules}
    [Invertible L] [Invertible M] (e : L ≅ M) :
    firstChernTotal (fieldChowSituation K) s L = firstChernTotal (fieldChowSituation K) s M := by
  let C := fieldChowSituation K
  ext x
  induction x using induction_ofChowGroup C s with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof k a =>
    obtain ⟨l, rfl⟩ : ∃ l : ℤ, k = l + 1 := ⟨k - 1, by omega⟩
    rw [firstChernTotal_ofChowGroup, firstChernTotal_ofChowGroup,
      Stacks.Chow.firstChernClassCapChow_congr C s l e]

/-- The canonical flat pullback transports the negative first Chern operator of a line. -/
theorem lineRoot_pullTotal (K : Type u) [Field K] {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s]
    (p : Y ⟶ X) [IsProper p] [Flat p] (d : ℕ) (hd : RelativeDimension p d)
    (L : X.Modules) (hL : HasRank L 1) (ξ : Chow.Group X) :
    letI := invertible_of_hasRank hL
    letI := Stacks.Chow.GenuineChern.isInvertible_pullback p L
    let C := fieldChowSituation K
    (-firstChernTotal C (p ≫ s) ((Scheme.Modules.pullback p).obj L)) (pullTotal C s p d hd ξ) =
      pullTotal C s p d hd ((-firstChernTotal C s L) ξ) := by
  let C := fieldChowSituation K
  let := invertible_of_hasRank hL
  let := (hasRank_iff L 1).mp hL
  let M := (Scheme.Modules.pullback p).obj L
  let : FinLocFreeOfRank M 1 := Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_pullback p L 1
  let : Invertible M := Stacks.Chow.GenuineChern.isInvertible_pullback p L
  let := finLocFree_of_rank (inferInstance : FinLocFreeOfRank L 1)
  let := finLocFree_of_rank (inferInstance : FinLocFreeOfRank M 1)
  have h := moduleChernTotal_flatPull C s p d hd L 1 ξ
  change moduleChernTotal C (p ≫ s) M 1 (pullTotal C s p d hd ξ) =
    pullTotal C s p d hd (moduleChernTotal C s L 1 ξ) at h
  rw [moduleChernTotal_of_rank C (p ≫ s) M 1, moduleChernTotal_of_rank C s L 1] at h
  change chernTotal C (p ≫ s) M 1 1 (pullTotal C s p d hd ξ) =
    pullTotal C s p d hd (chernTotal C s L 1 1 ξ) at h
  rw [chernTotal_one_of_line C (p ≫ s) M, chernTotal_one_of_line C s L] at h
  change -(firstChernTotal C (p ≫ s) M (pullTotal C s p d hd ξ)) =
    pullTotal C s p d hd (-(firstChernTotal C s L ξ))
  rw [map_neg, h]

/-- The proper projection formula transports the negative first Chern operator of a line. -/
theorem lineRoot_properPushTotal (K : Type u) [Field K] {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s]
    (p : Y ⟶ X) [IsProper p] (L : X.Modules) (hL : HasRank L 1) (ξ : Chow.Group Y) :
    letI := invertible_of_hasRank hL
    letI := Stacks.Chow.GenuineChern.isInvertible_pullback p L
    let C := fieldChowSituation K
    properPushTotal C s p ((-firstChernTotal C (p ≫ s) ((Scheme.Modules.pullback p).obj L)) ξ) =
      (-firstChernTotal C s L) (properPushTotal C s p ξ) := by
  let C := fieldChowSituation K
  let := invertible_of_hasRank hL
  let := Stacks.Chow.GenuineChern.isInvertible_pullback p L
  change (properPushTotal C s p)
    (-(firstChernTotal C (p ≫ s) ((Scheme.Modules.pullback p).obj L) ξ)) =
      -(firstChernTotal C s L (properPushTotal C s p ξ))
  rw [map_neg, properPushTotal_firstChernTotal]

section Cancellation

variable (K : Type u) [Field K] {X : Scheme.{u}} [IsNoetherian X]
  (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s]
  {R : Type*} [CommRing R] (ρ : R →+* AddMonoid.End (Chow.Group X))

/-- Applying Whitney along a complete filtration expresses its Chern series in its roots. -/
theorem bundleChernSeries_filtration {r : ℕ} (F : MomentFiltration X r) (z : Fin r → R)
    (hz : ∀ i, letI := invertible_of_hasRank (F.lineRank i)
      ρ (z i) = -firstChernTotal (fieldChowSituation K) s (F.line i)) :
    bundleChernSeries K s (F.obj (Fin.last r)) r (F.rank _) =
      PowerSeries.map ρ (∏ i, chernFactor (z i)) := by
  induction r with
  | zero =>
    rw [bundleChernSeries_rank_zero, Fin.prod_univ_zero, map_one]
  | succ r ih =>
    let F' := F.take r (Nat.le_succ r)
    have e := ih F' (fun i => z i.castSucc) (fun i => hz i.castSucc)
    obtain ⟨a, b, w, h⟩ := F.exactStep (Fin.last r)
    have hwhit := bundleChernSeries_whitney K s (ShortComplex.mk a b w) h
      (F.rank (Fin.last r).castSucc) (F.rank (Fin.last (r + 1))) (F.lineRank (Fin.last r))
    change bundleChernSeries K s (F.obj (Fin.last (r + 1))) (r + 1) _ =
      bundleChernSeries K s (F'.obj (Fin.last r)) r _ *
        bundleChernSeries K s (F.line (Fin.last r)) 1 _ at hwhit
    rw [Fin.prod_univ_castSucc, map_mul, hwhit, ← e]
    simp only [chernFactor, map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X,
      hz (Fin.last r)]
    rw [bundleChernSeries_line]

private theorem prod_prefix_add_active {n m : ℕ} (A : ExtractionData n m) (hm : Monotone A.b)
    (j : Fin m) (v : Fin m → R) :
    (∏ i : Fin (A.lambda j),
      v (i.castLE (show A.lambda j ≤ m from (Nat.sub_le ..).trans j.isLt.le))) *
        (∏ i ∈ A.I j, v i) = ∏ i : Fin j.val, v (i.castLE j.isLt.le) := by
  classical
  let pre := Finset.univ.filter (fun i : Fin m => i.val < A.lambda j)
  let prev := Finset.univ.filter (fun i : Fin m => i.val < j.val)
  have hprod (k : ℕ) (hk : k ≤ m) :
      (∏ i : Fin k, v (i.castLE hk)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), v i := by
    apply Finset.prod_bij (fun i _ => i.castLE hk)
    · intro i _
      simp [i.isLt]
    · intro i _ l _ h
      exact Fin.ext (congrArg (fun k : Fin m => k.val) h)
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact ⟨⟨i.val, hi.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro i _
      rfl
  have hdisj : Disjoint pre (A.I j) := by
    apply Finset.disjoint_left.mpr
    intro i hi ha
    exact ((mem_I_iff A hm i j).mp ha).1.not_gt (Finset.mem_filter.mp hi).2
  have hu : pre ∪ A.I j = prev := by
    ext i
    simp only [pre, prev, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_I_iff A hm i j]
    have : A.lambda j ≤ j.val := Nat.sub_le ..
    change i.val < A.lambda j ∨ A.lambda j ≤ i.val ∧ i.val < j.val ↔ i.val < j.val
    omega
  calc
    _ = (∏ i ∈ pre, v i) * ∏ i ∈ A.I j, v i :=
      congrArg (· * ∏ i ∈ A.I j, v i) (hprod (A.lambda j) ((Nat.sub_le ..).trans j.isLt.le))
    _ = ∏ i ∈ prev, v i := by rw [← Finset.prod_union hdisj, hu]
    _ = _ := (hprod j.val j.isLt.le).symm

private theorem bundleChernSeries_mul_segre {E : X.Modules} {r : ℕ} (hE : HasRank E r)
    (seg : ℕ → AddMonoid.End (Chow.Group X))
    (hseg : letI := (hasRank_iff E r).mp hE
      AreInverseChernSegre (chernTotal (fieldChowSituation K) s E r) seg) :
    bundleChernSeries K s E r hE * PowerSeries.mk seg = 1 := by
  let := (hasRank_iff E r).mp hE
  ext1 k
  rw [bundleChernSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa only [PowerSeries.coeff_mk, PowerSeries.coeff_one] using hseg.2 k

private theorem bundleChernSeries_isUnit (E : X.Modules) (r : ℕ) (hE : HasRank E r) :
    IsUnit (bundleChernSeries K s E r hE) := by
  let := (hasRank_iff E r).mp hE
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, bundleChernSeries, PowerSeries.coeff_mk,
    chernTotal_zero]
  exact isUnit_one

/-- The Segre series of the next quotient bundle is the complete series in the degree-zero
roots times the product of the uncancelled (active) earlier flag factors. -/
theorem segreSeries_stage {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid) (j : Fin m)
    (U : MomentFiltration X (A.b j + 1)) (W : MomentFiltration X j.val)
    {B Q : X.Modules}
    {aU : U.obj (Fin.last _) ⟶ B}
    {bU : B ⟶ W.obj ⟨A.lambda j, Nat.lt_succ_of_le (Nat.sub_le ..)⟩}
    {aW : W.obj (Fin.last _) ⟶ B} {bW : B ⟶ Q}
    {wU : aU ≫ bU = 0} {wW : aW ≫ bW = 0}
    (hU : (ShortComplex.mk aU bU wU).ShortExact) (hW : (ShortComplex.mk aW bW wW).ShortExact)
    (hQ : HasRank Q (A.b j - A.d j + 1))
    (seg : ℕ → AddMonoid.End (Chow.Group X))
    (hseg : letI := (hasRank_iff Q (A.b j - A.d j + 1)).mp hQ
      AreInverseChernSegre (chernTotal (fieldChowSituation K) s Q (A.b j - A.d j + 1)) seg)
    (u : Fin (A.b j + 1) → R) (z : Fin m → R)
    (hu : ∀ i, letI := invertible_of_hasRank (U.lineRank i)
      ρ (u i) = -firstChernTotal (fieldChowSituation K) s (U.line i))
    (hz : ∀ i : Fin j.val, letI := invertible_of_hasRank (W.lineRank i)
      ρ (z (i.castLE j.isLt.le)) = -firstChernTotal (fieldChowSituation K) s (W.line i)) :
    PowerSeries.mk seg =
      PowerSeries.map ρ ((∏ i ∈ A.I j, chernFactor (z i)) * completeSeries u) := by
  let W' := W.take (A.lambda j) (Nat.sub_le ..)
  have hU' := bundleChernSeries_filtration K s ρ U u hu
  have hW' := bundleChernSeries_filtration K s ρ W (fun i => z (i.castLE j.isLt.le)) hz
  have hV' := bundleChernSeries_filtration K s ρ W'
    (fun i => z (i.castLE ((Nat.sub_le ..).trans j.isLt.le)))
    (fun i => hz (i.castLE (Nat.sub_le ..)))
  have hB : HasRank B ((A.b j + 1) + A.lambda j) := (hasRank_iff _ _).mpr
    (Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact _ hU _ _
      ((hasRank_iff _ _).mp (U.rank (Fin.last _)))
      ((hasRank_iff _ _).mp (W'.rank (Fin.last _))))
  let E₀ := U.obj (Fin.last _)
  let V := W'.obj (Fin.last _)
  let W₀ := W.obj (Fin.last _)
  let : FinLocFreeOfRank E₀ (A.b j + 1) := (hasRank_iff _ _).mp (U.rank (Fin.last _))
  let : FinLocFreeOfRank V (A.lambda j) := (hasRank_iff _ _).mp (W'.rank (Fin.last _))
  let : FinLocFreeOfRank W₀ j.val := (hasRank_iff _ _).mp (W.rank (Fin.last _))
  let := (hasRank_iff _ _).mp hB
  let := (hasRank_iff _ _).mp hQ
  have ce := isChernFamily_chernTotal K s E₀ (A.b j + 1)
  have cv := isChernFamily_chernTotal K s V (A.lambda j)
  have cw := isChernFamily_chernTotal K s W₀ j.val
  have cb := isChernFamily_chernTotal K s B ((A.b j + 1) + A.lambda j)
  have cq := isChernFamily_chernTotal K s Q (A.b j - A.d j + 1)
  obtain ⟨se, _, hse⟩ := ce
  obtain ⟨sv, _, hsv⟩ := cv
  have eqRatio := segre_quotient_of_two_sequences chernIdentitiesInput s hU hW
    (gradedChernAction_of_family (isChernFamily_chernTotal K s E₀ (A.b j + 1)))
    (gradedChernAction_of_family cb)
    (gradedChernAction_of_family (isChernFamily_chernTotal K s V (A.lambda j)))
    (gradedChernAction_of_family cw) (gradedChernAction_of_family cq) hse hsv hseg
  let CW := bundleChernSeries K s W₀ j.val (W.rank _)
  let J := ∏ i ∈ A.I j, chernFactor (z i)
  change PowerSeries.mk seg = PowerSeries.mk sv * PowerSeries.mk se * CW at eqRatio
  have eSE : PowerSeries.mk se = PowerSeries.map ρ (completeSeries u) := by
    apply (bundleChernSeries_isUnit K s E₀ (A.b j + 1) (U.rank _)).mul_right_inj.mp
    rw [bundleChernSeries_mul_segre K s _ se hse]
    change 1 = bundleChernSeries K s _ (A.b j + 1) (U.rank (Fin.last _)) * _
    rw [hU', ← map_mul, prod_chernFactor_mul_completeSeries, map_one]
  have eSV : PowerSeries.mk sv * CW = PowerSeries.map ρ J := by
    apply (bundleChernSeries_isUnit K s V (A.lambda j) (W'.rank _)).mul_right_inj.mp
    rw [← mul_assoc, bundleChernSeries_mul_segre K s _ sv hsv, one_mul]
    change bundleChernSeries K s _ j.val (W.rank (Fin.last _)) =
      bundleChernSeries K s _ (A.lambda j) (W'.rank (Fin.last _)) * _
    rw [hW', hV', ← map_mul]
    exact congrArg (PowerSeries.map ρ) (prod_prefix_add_active A hA.1 j
      (fun i => chernFactor (z i))).symm
  have hcomm : Commute (PowerSeries.mk se) CW := by
    rw [eSE]
    change Commute _ (bundleChernSeries K s _ j.val (W.rank (Fin.last _)))
    rw [hW']
    exact (Commute.all _ _).map (PowerSeries.map ρ)
  rw [eqRatio, mul_assoc, hcomm.eq, ← mul_assoc, eSV, eSE, ← map_mul]

end Cancellation

/-- A single column of the incidence-tower pushforward. The two sequences present the same
bound by its degree-zero and shifted pieces and by its subbundle of the previous flag.
All input classes are on the preceding stage. The line is the new universal line. -/
theorem geometric_step_moment {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid) (j : Fin m)
    {X P : Scheme} [IsNoetherian X] [IsNoetherian P]
    (s : X ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType s]
    (p : P ⟶ X) [IsProper p] [Smooth p] (hd : RelativeDimension p (A.b j - A.d j))
    (U : MomentFiltration X (A.b j + 1)) (W : MomentFiltration X j.val)
    {B Q : X.Modules} {L : P.Modules} {i : L ⟶ (Scheme.Modules.pullback p).obj Q}
    (hp : IsProjectiveBundleOfLines p Q i) (hQ : HasRank Q (A.b j - A.d j + 1))
    {aU : U.obj (Fin.last _) ⟶ B}
    {bU : B ⟶ W.obj ⟨A.lambda j, Nat.lt_succ_of_le (Nat.sub_le ..)⟩}
    {aW : W.obj (Fin.last _) ⟶ B} {bW : B ⟶ Q}
    {wU : aU ≫ bU = 0} {wW : aW ≫ bW = 0}
    (hU : (ShortComplex.mk aU bU wU).ShortExact) (hW : (ShortComplex.mk aW bW wW).ShortExact)
    {R : Type*} [CommRing R] (ρ : R →+* AddMonoid.End (Chow.Group X))
    (u : Fin (A.b j + 1) → R) (z : Fin m → R)
    (hu : ∀ i, letI := invertible_of_hasRank (U.lineRank i)
      ρ (u i) = -firstChernTotal (fieldChowSituation ℂ) s (U.line i))
    (hz : ∀ i : Fin j.val, letI := invertible_of_hasRank (W.lineRank i)
      ρ (z (i.castLE j.isLt.le)) = -firstChernTotal (fieldChowSituation ℂ) s (W.line i))
    (a : ℕ) (ξ : Chow.Group X) :
    letI := invertible_of_hasRank hp.2.1.2.1
    let C := fieldChowSituation ℂ
    properPushTotal C s p
        (((-firstChernTotal C (p ≫ s) L) ^ a) (pullTotal C s p (A.b j - A.d j) hd ξ)) =
      ρ (residueUnivariate (A.b j) u
        (Polynomial.X ^ a * ∏ i ∈ A.I j, (Polynomial.X - Polynomial.C (z i)))) ξ := by
  obtain ⟨seg, hseg, hm⟩ := projective_stage_moment s p (A.b j - A.d j) hd hp hQ
  have he := segreSeries_stage ℂ s ρ A hA j U W hU hW hQ seg hseg u z hu hz
  dsimp only
  rw [hm, tower_step_moment A hA.1 j u z a]
  split_ifs with ha
  · have hc := congrArg (PowerSeries.coeff (a - (A.b j - A.d j))) he
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_map] at hc
    rw [hc]
  · rw [map_zero]
    rfl

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The concrete bound is the degree-zero bundle plus the earlier bundle identified by shift.
In this version the first sequence is split, and the other is the cokernel of the old flag
inclusion into that bound. -/
theorem geometric_step_moment_biprod {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid) (j : Fin m)
    {X P : Scheme} [IsNoetherian X] [IsNoetherian P]
    (s : X ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType s]
    (p : P ⟶ X) [IsProper p] [Smooth p] (hd : RelativeDimension p (A.b j - A.d j))
    (U : MomentFiltration X (A.b j + 1)) (W : MomentFiltration X j.val)
    (oldIncl : W.obj (Fin.last _) ⟶
      U.obj (Fin.last _) ⊞ W.obj ⟨A.lambda j, Nat.lt_succ_of_le (Nat.sub_le ..)⟩)
    [Mono oldIncl] {L : P.Modules} {i : L ⟶ (Scheme.Modules.pullback p).obj (cokernel oldIncl)}
    (hp : IsProjectiveBundleOfLines p (cokernel oldIncl) i)
    (hQ : HasRank (cokernel oldIncl) (A.b j - A.d j + 1))
    {R : Type*} [CommRing R] (ρ : R →+* AddMonoid.End (Chow.Group X))
    (u : Fin (A.b j + 1) → R) (z : Fin m → R)
    (hu : ∀ i, letI := invertible_of_hasRank (U.lineRank i)
      ρ (u i) = -firstChernTotal (fieldChowSituation ℂ) s (U.line i))
    (hz : ∀ i : Fin j.val, letI := invertible_of_hasRank (W.lineRank i)
      ρ (z (i.castLE j.isLt.le)) = -firstChernTotal (fieldChowSituation ℂ) s (W.line i))
    (a : ℕ) (ξ : Chow.Group X) :
    letI := invertible_of_hasRank hp.2.1.2.1
    let C := fieldChowSituation ℂ
    properPushTotal C s p
        (((-firstChernTotal C (p ≫ s) L) ^ a) (pullTotal C s p (A.b j - A.d j) hd ξ)) =
      ρ (residueUnivariate (A.b j) u
        (Polynomial.X ^ a * ∏ i ∈ A.I j, (Polynomial.X - Polynomial.C (z i)))) ξ := by
  have hU := (ShortComplex.Splitting.ofHasBinaryBiproduct (U.obj (Fin.last _))
    (W.obj ⟨A.lambda j, Nat.lt_succ_of_le (Nat.sub_le ..)⟩)).shortExact
  have hW := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel oldIncl)
  exact geometric_step_moment A hA j s p hd U W hp hQ hU hW ρ u z hu hz a ξ

end TasepSchubert.Tower
