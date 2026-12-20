/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Tower.GeometricMoment
public import TasepSchubert.Defs.Residue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.Data.Fintype.BigOperators
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CapRuleTensor
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import TasepSchubert.Bridge.ChernFamilyComparison
import TasepSchubert.Bridge.ChernTwists
import TasepSchubert.Bridge.ChernIdentities
import TasepSchubert.Bridge.ChernAction
import TasepSchubert.Proof.Tower.Segre

/-!
# The incidence Chern class

Whitney for the incidence filtration reduces the top class to the top classes of
its successive quotients. The line twist of each row prefix contributes its row
roots shifted by the corresponding quotient-line root of the tower flag.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow Bridge Tower
open Stacks.Chow (fieldChowSituation)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf
  isFiniteLocallyFreeOfRank_dualSheaf)

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
  (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s]

/-- The canonical top Chern operator of the dual of a fixed-rank bundle. -/
def dualTopChern (E : X.Modules) (r : ℕ) (hE : HasRank E r) :
    AddMonoid.End (Chow.Group X) :=
  letI := (hasRank_iff E r).mp hE
  letI := isFiniteLocallyFreeOfRank_dualSheaf E r (inferInstance : FinLocFreeOfRank E r)
  chernTotal (fieldChowSituation K) s (dualSheaf E) r r

private theorem dualTopChern_eq (E : X.Modules) (r : ℕ) (hE : HasRank E r) :
    letI := (hasRank_iff E r).mp hE
    dualTopChern s E r hE = ((-1 : ℤ) ^ r) • chernTotal (fieldChowSituation K) s E r r := by
  let := (hasRank_iff E r).mp hE
  exact chernTotal_dual (fieldChowSituation K) s E r r

/-- The top coefficient in Whitney's formula involves only the top coefficients of the ends,
including after taking duals. -/
theorem dualTopChern_whitney (S : ShortComplex X.Modules) (hS : S.ShortExact) {a b : ℕ}
    (h₁ : HasRank S.X₁ a) (h₂ : HasRank S.X₂ (a + b)) (h₃ : HasRank S.X₃ b) :
    dualTopChern s S.X₂ (a + b) h₂ =
      dualTopChern s S.X₁ a h₁ * dualTopChern s S.X₃ b h₃ := by
  let := (hasRank_iff S.X₁ a).mp h₁
  let := (hasRank_iff S.X₂ (a + b)).mp h₂
  let := (hasRank_iff S.X₃ b).mp h₃
  let C := fieldChowSituation K
  have h := (chernIdentitiesInput s).2.2.2 S _ _ _ hS
    (gradedChernAction_of_family (isChernFamily_chernTotal K s S.X₁ a))
    (gradedChernAction_of_family (isChernFamily_chernTotal K s S.X₂ (a + b)))
    (gradedChernAction_of_family (isChernFamily_chernTotal K s S.X₃ b)) (a + b)
  rw [Finset.sum_eq_single a] at h
  · rw [Nat.add_sub_cancel_left] at h
    rw [dualTopChern_eq, dualTopChern_eq, dualTopChern_eq, h, pow_add,
      smul_mul_assoc, mul_smul_comm, smul_smul]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with hi | hi
    · rw [chernTotal_of_gt C s S.X₃ b (by omega), mul_zero]
    · rw [chernTotal_of_gt C s S.X₁ a hi, zero_mul]
  · intro ha
    exact (ha (Finset.mem_range.mpr (by omega))).elim

/-- The canonical dual top operator agrees with the top of any valid Chern-family witness. -/
theorem dualTopChern_eq_family {E : X.Modules} {r : ℕ} (hE : HasRank E r)
    {A : ℕ → AddMonoid.End (Chow.Group X)} (hA : IsChernFamily s (dualSheaf E) r A) :
    dualTopChern s E r hE = A r := by
  let := (hasRank_iff E r).mp hE
  let := isFiniteLocallyFreeOfRank_dualSheaf E r (inferInstance : FinLocFreeOfRank E r)
  exact congrFun (eq_chernTotal_of_isChernFamily K s hA).symm r

private theorem coeff_powSeries_mul_geom {R : Type*} [CommRing R]
    (P : PowerSeries R) (t : R) (r : ℕ) :
    PowerSeries.coeff r (P * PowerSeries.mk (t ^ ·)) =
      ∑ i ∈ Finset.range (r + 1), P.coeff i * t ^ (r - i) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_mk]

private theorem coeff_prod_chernFactor_gt {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin r → R) {k : ℕ} (hk : r < k) :
    PowerSeries.coeff k (∏ i, chernFactor (x i)) = 0 := by
  induction r generalizing k with
  | zero => simp [PowerSeries.coeff_one, hk.ne']
  | succ r ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    let P := ∏ i : Fin r, chernFactor (x i.castSucc)
    rw [Fin.prod_univ_castSucc]
    change PowerSeries.coeff (k + 1) (P * (1 - PowerSeries.C (x (Fin.last r)) * PowerSeries.X)) = 0
    rw [mul_sub, mul_one, map_sub, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_C, ih _ (by omega), ih _ (by omega), zero_mul, sub_zero]

private theorem coeff_prod_chernFactor_mul_geom {R : Type*} [CommRing R] {r : ℕ}
    (x : Fin r → R) (t : R) :
    PowerSeries.coeff r ((∏ i, chernFactor (x i)) * PowerSeries.mk (t ^ ·)) =
      ∏ i, (t - x i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    let P := ∏ i : Fin r, chernFactor (x i.castSucc)
    let G := PowerSeries.mk (t ^ ·)
    have hp : (P * G).coeff (r + 1) = (P * G).coeff r * t := by
      rw [coeff_powSeries_mul_geom, coeff_powSeries_mul_geom, Finset.sum_range_succ,
        coeff_prod_chernFactor_gt _ (Nat.lt_succ_self r), zero_mul, add_zero,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_assoc, ← pow_succ, show r + 1 - i = r - i + 1 by
        have := Finset.mem_range.mp hi
        omega]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    change (P * chernFactor (x (Fin.last r)) * G).coeff (r + 1) = _
    rw [mul_right_comm P, chernFactor, mul_sub, mul_one, map_sub, ← mul_assoc,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, hp, ← mul_sub, ih]

private theorem map_coeff {R T : Type*} [Semiring R] [Semiring T] (ρ : R →+* T)
    (P : PowerSeries R) (k : ℕ) : (PowerSeries.map ρ P).coeff k = ρ (P.coeff k) := by
  simp

/-- A row prefix twisted by the tower quotient line has, after dualizing, top Chern
operator given by the product of the sums of the two dual first Chern roots. -/
theorem dualTopChern_tensor_prefix {R : Type*} [CommRing R]
    (ρ : R →+* AddMonoid.End (Chow.Group X)) {r : ℕ} (F : MomentFiltration X r)
    (x : Fin r → R) (z : R) (L : X.Modules) (hL : HasRank L 1)
    (hx : ∀ i, letI := invertible_of_hasRank (F.lineRank i)
      ρ (x i) = -firstChernTotal (fieldChowSituation K) s (F.line i))
    (hz : letI := invertible_of_hasRank hL
      ρ z = -firstChernTotal (fieldChowSituation K) s L)
    (hT : HasRank (Scheme.Modules.tensorObj (F.obj (Fin.last r)) L) r) :
    dualTopChern s _ r hT = ρ (∏ i, (x i + z)) := by
  let C := fieldChowSituation K
  let E := F.obj (Fin.last r)
  let T := Scheme.Modules.tensorObj E L
  let := invertible_of_hasRank hL
  let := (hasRank_iff E r).mp (F.rank (Fin.last r))
  let := (hasRank_iff T r).mp hT
  let P := ∏ i, chernFactor (x i)
  have hc (i : ℕ) : chernTotal C s E r i = ρ (P.coeff i) := by
    have h := congrArg (PowerSeries.coeff i) (bundleChernSeries_filtration K s ρ F x hx)
    simpa only [bundleChernSeries, PowerSeries.coeff_mk, map_coeff] using h
  have ht := chernFamilyTopTensor K s (isChernFamily_chernTotal K s E r)
    (isChernFamily_chernTotal K s T r) (isFirstChernOperator_firstChernTotal K s L hL)
  have hz' : firstChernTotal C s L = ρ (-z) := by simp [C, hz]
  have hs : chernTotal C s T r r = ρ ((P * PowerSeries.mk ((-z) ^ ·)).coeff r) := by
    rw [ht, coeff_powSeries_mul_geom, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hz', hc, mul_comm (P.coeff i), map_mul, map_pow]
  rw [dualTopChern_eq, hs, ← map_zsmul, coeff_prod_chernFactor_mul_geom]
  congr 1
  have hneg (i : Fin r) : -z - x i = -(x i + z) := by ring
  simp only [hneg, Finset.prod_neg, Finset.card_univ, Fintype.card_fin, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul,
    one_pow]

omit [AlgebraicGeometry.IsNoetherian X] in
/-- A line twist preserves the rank of a bundle. -/
theorem hasRank_tensor_line {E L : X.Modules} {r : ℕ} (hE : HasRank E r) (hL : HasRank L 1) :
    HasRank (Scheme.Modules.tensorObj E L) r := by
  let := (hasRank_iff E r).mp hE
  let := invertible_of_hasRank hL
  exact (hasRank_iff _ _).mpr
    (Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_sheafTensor E r L)

/-- The roots used in the incidence calculation are the first Chern operators of the dual
quotient lines. -/
theorem incidence_root_eq_of_dual {L : X.Modules} (hL : HasRank L 1)
    {c : AddMonoid.End (Chow.Group X)} (hc : IsFirstChernOperator (dualSheaf L) c) :
    letI := invertible_of_hasRank hL
    c = -firstChernTotal (fieldChowSituation K) s L := by
  let := invertible_of_hasRank hL
  let := invertible_of_hasRank hc.1
  rw [eq_firstChernTotal K s _ hc]
  exact firstChernTotal_dual (fieldChowSituation K) s L

/-- A bundle filtration by extensions of fixed-rank quotients. The quotient ranks need not
be one: in the incidence construction each quotient is a row prefix tensored with a line. -/
structure IncidenceChernFiltration {X : Scheme.{u}} {m : ℕ}
    (Q : Fin m → X.Modules) (a : Fin m → ℕ) where
  /-- The members of the filtration, including the rank-zero initial term. -/
  obj : Fin (m + 1) → X.Modules
  /-- The rank of each member. -/
  rank : Fin (m + 1) → ℕ
  /-- The members are bundles of the specified ranks. -/
  hasRank : ∀ i, HasRank (obj i) (rank i)
  /-- The initial member has rank zero. -/
  rank_zero : rank 0 = 0
  /-- Each rank increases by the rank of the new quotient. -/
  rank_step : ∀ j, rank j.succ = rank j.castSucc + a j
  /-- The successive quotient sequences. -/
  exactStep : ∀ j, ∃ (f : obj j.castSucc ⟶ obj j.succ) (g : obj j.succ ⟶ Q j)
    (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact

omit [AlgebraicGeometry.IsNoetherian X] in
/-- Build the Chern filtration from successive exact sequences. Its ranks are the cumulative
sums of the quotient ranks, so only the initial and quotient ranks need to be supplied. -/
def IncidenceChernFiltration.ofExact {m : ℕ} {Q : Fin m → X.Modules} {a : Fin m → ℕ}
    (A : Fin (m + 1) → X.Modules) (h₀ : HasRank (A 0) 0) (hQ : ∀ j, HasRank (Q j) (a j))
    (h : ∀ j, ∃ (f : A j.castSucc ⟶ A j.succ) (g : A j.succ ⟶ Q j) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact) : IncidenceChernFiltration Q a := by
  let r : Fin (m + 1) → ℕ := Fin.induction 0 (fun j r => r + a j)
  refine ⟨A, r, ?_, rfl, fun j => Fin.induction_succ _ _ _, h⟩
  intro i
  induction i using Fin.induction with
  | zero => exact h₀
  | succ j ih =>
    obtain ⟨f, g, w, hS⟩ := h j
    have hr : HasRank (A j.succ) (r j.castSucc + a j) := (hasRank_iff _ _).mpr
      (Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact _ hS _ _
        ((hasRank_iff _ _).mp ih) ((hasRank_iff _ _).mp (hQ j)))
    simpa only [r, Fin.induction_succ] using hr

open CategoryTheory.Limits in
omit [AlgebraicGeometry.IsNoetherian X] in
/-- Build the Chern filtration directly from inclusions and isomorphisms of their cokernels
with the desired quotient bundles. -/
def IncidenceChernFiltration.ofCokernels {m : ℕ} {Q : Fin m → X.Modules} {a : Fin m → ℕ}
    (A : Fin (m + 1) → X.Modules) (h₀ : HasRank (A 0) 0) (hQ : ∀ j, HasRank (Q j) (a j))
    (f : ∀ j, A j.castSucc ⟶ A j.succ) (hf : ∀ j, Mono (f j))
    (e : ∀ j, cokernel (f j) ≅ Q j) : IncidenceChernFiltration Q a :=
  .ofExact A h₀ hQ (fun j => by
    let := hf j
    let S := ShortComplex.mk (f j) (cokernel.π (f j)) (cokernel.condition (f j))
    let T := ShortComplex.mk (f j) (cokernel.π (f j) ≫ (e j).hom) (by simp)
    let i : S ≅ T := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (e j) (by simp [S, T])
      (by simp [S, T])
    exact ⟨T.f, T.g, T.zero, ShortComplex.shortExact_of_iso i
      (ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel (f j)))⟩)

private theorem dualTopChern_rank_congr (E : X.Modules) {a b : ℕ} (ha : HasRank E a)
    (hb : HasRank E b) (h : a = b) : dualTopChern s E a ha = dualTopChern s E b hb := by
  subst b
  rfl

private theorem dualTopChern_rank_zero (E : X.Modules) (h : HasRank E 0) :
    dualTopChern s E 0 h = 1 := by
  let := (hasRank_iff E 0).mp h
  let := isFiniteLocallyFreeOfRank_dualSheaf E 0 (inferInstance : FinLocFreeOfRank E 0)
  exact chernTotal_zero _ _ _ _

/-- Whitney along the incidence filtration multiplies the dual top Chern operators of
its quotient bundles. The products are formed in a common commutative coefficient ring. -/
theorem IncidenceChernFiltration.dualTopChern_eq_prod {R : Type*} [CommRing R]
    (ρ : R →+* AddMonoid.End (Chow.Group X)) {m : ℕ}
    {Q : Fin m → X.Modules} {a : Fin m → ℕ}
    (A : IncidenceChernFiltration Q a) (hQ : ∀ j, HasRank (Q j) (a j)) (q : Fin m → R)
    (hq : ∀ j, dualTopChern s (Q j) (a j) (hQ j) = ρ (q j)) :
    dualTopChern s (A.obj (Fin.last m)) (A.rank (Fin.last m)) (A.hasRank _) = ρ (∏ j, q j) := by
  let q' (i : ℕ) := if hi : i < m then q ⟨i, hi⟩ else 1
  have H (i : Fin (m + 1)) : dualTopChern s (A.obj i) (A.rank i) (A.hasRank i) =
      ρ (∏ j ∈ Finset.range i.val, q' j) := by
    induction i using Fin.induction with
    | zero =>
      have h₀ : HasRank (A.obj 0) 0 :=
        (congrArg (fun r => HasRank (A.obj 0) r) A.rank_zero).mp (A.hasRank 0)
      change _ = ρ (∏ j ∈ Finset.range 0, q' j)
      rw [dualTopChern_rank_congr s _ (A.hasRank 0) h₀ A.rank_zero,
        dualTopChern_rank_zero, Finset.prod_range_zero, map_one]
    | succ j ih =>
      obtain ⟨f, g, w, h⟩ := A.exactStep j
      have hr : HasRank (A.obj j.succ) (A.rank j.castSucc + a j) :=
        A.rank_step j ▸ A.hasRank j.succ
      have hw := dualTopChern_whitney s (ShortComplex.mk f g w) h
        (A.hasRank j.castSucc) hr (hQ j)
      change dualTopChern s (A.obj j.succ) _ hr =
        dualTopChern s (A.obj j.castSucc) _ (A.hasRank j.castSucc) *
          dualTopChern s (Q j) _ (hQ j) at hw
      change _ = ρ (∏ k ∈ Finset.range (j.val + 1), q' k)
      rw [dualTopChern_rank_congr s _ (A.hasRank j.succ) hr (A.rank_step j),
        hw, ih, hq, ← map_mul, Finset.prod_range_succ]
      simp [q', j.isLt]
  rw [Finset.prod_fin_eq_prod_range]
  exact H (Fin.last m)

/-- The two flags have Chern series with the stated roots, by Whitney on their quotient lines. -/
theorem incidence_flags_chernSeries {R : Type*} [CommRing R]
    (ρ : R →+* AddMonoid.End (Chow.Group X)) {n m : ℕ}
    (U : MomentFiltration X n) (W : MomentFiltration X m) (x : Fin n → R) (z : Fin m → R)
    (hx : ∀ p, letI := invertible_of_hasRank (U.lineRank p)
      ρ (x p) = -firstChernTotal (fieldChowSituation K) s (U.line p))
    (hz : ∀ j, letI := invertible_of_hasRank (W.lineRank j)
      ρ (z j) = -firstChernTotal (fieldChowSituation K) s (W.line j)) :
    bundleChernSeries K s (U.obj (Fin.last n)) n (U.rank _) =
        PowerSeries.map ρ (∏ p, chernFactor (x p)) ∧
      bundleChernSeries K s (W.obj (Fin.last m)) m (W.rank _) =
        PowerSeries.map ρ (∏ j, chernFactor (z j)) :=
  ⟨bundleChernSeries_filtration K s ρ U x hx, bundleChernSeries_filtration K s ρ W z hz⟩

/-- Over any Noetherian base of finite type over a field, a filtration with quotients
`U_(n-1-d_j) ⊗ (W_j/W_(j-1))` has `c_top(A*) = B(x, ζ)` as operators on total Chow homology. -/
theorem incidence_dualTopChern_eq_B {n m : ℕ} (b : Fin m → ℕ)
    (ρ : MovePolynomial m →+* AddMonoid.End (Chow.Group X))
    (U : MomentFiltration X (n - 1)) (W : MomentFiltration X m)
    (hx : ∀ p, letI := invertible_of_hasRank (U.lineRank p)
      ρ (MvPolynomial.C (xVar (p.val + 1))) = -firstChernTotal (fieldChowSituation K) s (U.line p))
    (hz : ∀ j, letI := invertible_of_hasRank (W.lineRank j)
      ρ (MvPolynomial.X j) = -firstChernTotal (fieldChowSituation K) s (W.line j))
    (A : let a (j : Fin m) := n - 1 - incomingMoveCount b j
      IncidenceChernFiltration (X := X)
        (fun j => Scheme.Modules.tensorObj (U.obj ⟨a j, Nat.lt_succ_of_le (Nat.sub_le ..)⟩)
          (W.line j)) a) :
    dualTopChern s (A.obj (Fin.last m)) (A.rank (Fin.last m)) (A.hasRank _) = ρ (B n b) := by
  let a (j : Fin m) := n - 1 - incomingMoveCount b j
  let Ua (j : Fin m) := U.take (a j) (Nat.sub_le ..)
  let hQ (j : Fin m) := hasRank_tensor_line ((Ua j).rank (Fin.last (a j))) (W.lineRank j)
  let q (j : Fin m) : MovePolynomial m := ∏ p ∈ Finset.range (a j),
    (MvPolynomial.C (xVar (p + 1)) + MvPolynomial.X j)
  change _ = ρ (∏ j, q j)
  apply A.dualTopChern_eq_prod s ρ hQ q
  intro j
  rw [show q j = ∏ p : Fin (a j), (MvPolynomial.C (xVar (p.val + 1)) + MvPolynomial.X j) by
    exact (Fin.prod_univ_eq_prod_range _ _).symm]
  exact dualTopChern_tensor_prefix s ρ (Ua j) (fun p => MvPolynomial.C (xVar (p.val + 1)))
    (MvPolynomial.X j) (W.line j) (W.lineRank j) (fun p => hx (p.castLE (Nat.sub_le ..)))
    (hz j) (hQ j)

end TasepSchubert.Geometry
