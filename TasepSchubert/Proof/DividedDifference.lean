/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Residue
import TasepSchubert.Defs.Schubert
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Tactic.Ring

/-!
# Divided differences and residues

The site indexed by `i : Fin n` has subscript `i.val + 1` in the paper.
-/

public section

open scoped BigOperators
open Finset

namespace TasepSchubert

namespace DividedDifference

open scoped Polynomial

variable {A : Type*} [CommRing A]

/-- The last-variable-free multisets are the multisets in the smaller alphabet. -/
private theorem sum_without_last {b d : ℕ} (a : Fin (b + 2) → A) :
    ∑ s ∈ (univ : Finset (Sym (Fin (b + 2)) d)).filter (fun s => Fin.last (b + 1) ∉ s),
      (s.val.map a).prod =
    ∑ s : Sym (Fin (b + 1)) d, (s.val.map (a ∘ Fin.castSucc)).prod := by
  classical
  symm
  refine sum_bij (fun s _ => s.map Fin.castSucc) ?_ ?_ ?_ ?_
  · intro s _
    simp only [mem_filter, mem_univ, true_and]
    change Fin.last (b + 1) ∉ s.val.map Fin.castSucc
    simp [Multiset.mem_map, Fin.castSucc_ne_last]
  · intro s _ t _ h
    exact Subtype.ext
      (Multiset.map_injective (Fin.castSucc_injective _) (congrArg Subtype.val h))
  · intro s hs
    have hl := (mem_filter.mp hs).2
    refine ⟨s.map (Fin.lastCases 0 id), mem_univ _, Subtype.ext ?_⟩
    change (s.val.map (Fin.lastCases 0 id)).map Fin.castSucc = s.val
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' s.val]
    apply Multiset.map_congr rfl
    intro i hi
    have hne : i ≠ Fin.last (b + 1) := fun h => hl (h ▸ hi)
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
    simp
  · intro s _
    exact congrArg Multiset.prod (Multiset.map_map _ _ _).symm

/-- Multisets containing the last letter are obtained by adjoining that letter once. -/
private theorem sum_with_last {b d : ℕ} (a : Fin (b + 2) → A) :
    ∑ s ∈ (univ : Finset (Sym (Fin (b + 2)) (d + 1))).filter (fun s => Fin.last (b + 1) ∈ s),
      (s.val.map a).prod =
    a (Fin.last (b + 1)) * ∑ s : Sym (Fin (b + 2)) d, (s.val.map a).prod := by
  classical
  rw [mul_sum]
  symm
  refine sum_bij (fun s _ => Fin.last (b + 1) ::ₛ s) ?_ ?_ ?_ ?_
  · simp
  · intro s _ t _ h
    exact (Sym.cons_inj_right _ _ _).mp h
  · intro s hs
    obtain ⟨t, rfl⟩ := Sym.exists_cons_of_mem (mem_filter.mp hs).2
    exact ⟨t, mem_univ _, rfl⟩
  · intro s _
    change _ = ((Fin.last (b + 1) ::ₘ s.val).map a).prod
    rw [Multiset.map_cons, Multiset.prod_cons]

/-- The complete homogeneous functions satisfy the recurrence for adjoining one root. -/
private theorem hsymm_step {b d : ℕ} (a : Fin (b + 2) → A) :
    MvPolynomial.eval a (MvPolynomial.hsymm _ A (d + 1)) =
      a (Fin.last (b + 1)) * MvPolynomial.eval a (MvPolynomial.hsymm _ A d) +
      MvPolynomial.eval (a ∘ Fin.castSucc) (MvPolynomial.hsymm _ A (d + 1)) := by
  classical
  simp only [MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map,
    Function.comp_def, MvPolynomial.eval_X]
  exact (sum_filter_add_sum_filter_not (s := univ) (p := fun s => Fin.last (b + 1) ∈ s)
    (fun s : Sym (Fin (b + 2)) (d + 1) => (s.val.map a).prod)).symm.trans
      (congrArg₂ (· + ·) (sum_with_last a) (sum_without_last a))

/-- Multiplication by `z - a_last` cancels the last denominator factor on powers. -/
private theorem residuePower_step {b d : ℕ} (a : Fin (b + 2) → A) :
    residuePower (b + 1) a (d + 1) - a (Fin.last (b + 1)) * residuePower (b + 1) a d =
      residuePower b (a ∘ Fin.castSucc) d := by
  rcases lt_trichotomy d b with h | rfl | h
  · rw [residuePower_of_lt _ (by omega), residuePower_of_lt _ (by omega),
      residuePower_of_lt _ h, mul_zero, sub_zero]
  · rw [residuePower_of_le _ le_rfl, residuePower_of_lt _ (by omega),
      residuePower_of_le _ le_rfl]
    simp
  · rw [residuePower_of_le _ (by omega), residuePower_of_le _ (by omega),
      residuePower_of_le _ (by omega)]
    have hd : d + 1 - (b + 1) = d - (b + 1) + 1 := by omega
    have he : d - b = d - (b + 1) + 1 := by omega
    rw [hd, he, hsymm_step, add_sub_cancel_left]

/-- Cancelling `z - a_last` leaves the residue in the other roots. -/
private theorem residue_cancel {b : ℕ} (a : Fin (b + 2) → A) (p : A[X]) :
    residueUnivariate (b + 1) a ((Polynomial.X - Polynomial.C (a (Fin.last (b + 1)))) * p) =
      residueUnivariate b (a ∘ Fin.castSucc) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq]
  | monomial d c =>
    simp only [sub_mul, Polynomial.X_mul_monomial, Polynomial.C_mul_monomial, map_sub,
      residueUnivariate_monomial]
    rw [← residuePower_step a (d := d)]
    ring

/-- A linear site factor `1 - a t_i` in the formal series ring. -/
private noncomputable def lin {n : ℕ} (a : A) (i : Fin n) : MvPowerSeries (Fin n) A :=
  1 - MvPowerSeries.C a * MvPowerSeries.X i

/-- Every linear site factor has unit constant coefficient. -/
private theorem lin_unit {n : ℕ} (a : A) (i : Fin n) : IsUnit (lin a i) := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  simp [lin]

/-- Inverse of a linear site factor, i.e. the corresponding geometric series. -/
private noncomputable def geom {n : ℕ} (a : A) (i : Fin n) : MvPowerSeries (Fin n) A :=
  (lin a i).invOfUnit 1

/-- Geometric series cancel their respective linear factors. -/
private theorem lin_geom {n : ℕ} (a : A) (i : Fin n) : lin a i * geom a i = 1 := by
  apply MvPowerSeries.mul_invOfUnit
  simp [lin]

/-- Cancelling the last site factor removes the last site from `H`. -/
private theorem clear_H {n : ℕ} (a : A) (i : Fin n) :
    lin a i * H (i.val + 1) a = H i.val a := by
  classical
  ext d
  rw [lin, sub_mul, one_mul, map_sub, mul_assoc, MvPowerSeries.coeff_C_mul]
  change _ - a * MvPowerSeries.coeff d
    (MvPowerSeries.monomial (Finsupp.single i 1) 1 * H (i.val + 1) a) = _
  rw [MvPowerSeries.coeff_monomial_mul]
  let s (L : ℕ) := (univ : Finset (Fin n)).filter (fun c => c.val < L)
  simp only [coeff_H]
  change (if d.support ⊆ s (i.val + 1) then a ^ d.sum (fun _ e => e) else 0) -
    a * (if Finsupp.single i 1 ≤ d then
      1 * (if (d - Finsupp.single i 1).support ⊆ s (i.val + 1) then
        a ^ (d - Finsupp.single i 1).sum (fun _ e => e) else 0) else 0) =
    if d.support ⊆ s i.val then a ^ d.sum (fun _ e => e) else 0
  have hi : i ∈ s (i.val + 1) := by simp [s]
  have hi' : i ∉ s i.val := by simp [s]
  by_cases h : Finsupp.single i 1 ≤ d
  · let e := d - Finsupp.single i 1
    have he : Finsupp.single i 1 + e = d := add_tsub_cancel_of_le h
    have hs : d.support = {i} ∪ e.support := by
      rw [← he, Finsupp.support_add_eq_union, Finsupp.support_single _ one_ne_zero]
    have hsum : d.sum (fun _ e => e) = e.sum (fun _ e => e) + 1 := by
      rw [← he, Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp),
        add_comm]
    simp [h, hs, insert_subset_iff, hi, hi', hsum, e, pow_succ', mul_ite]
  · have hz : i ∉ d.support := by
      simpa [Finsupp.single_le_iff, Finsupp.mem_support_iff, Nat.one_le_iff_ne_zero] using h
    have hs : d.support ⊆ s (i.val + 1) ↔ d.support ⊆ s i.val := by
      refine ⟨?_, fun h j hj => mem_filter.mpr
        ⟨mem_univ _, Nat.lt_succ_of_lt (mem_filter.mp (h hj)).2⟩⟩
      intro h j hj
      have hjne : j.val ≠ i.val := fun he => hz (Fin.ext he ▸ hj)
      have hjlt := (mem_filter.mp (h hj)).2
      exact mem_filter.mpr ⟨mem_univ _, by omega⟩
    simp [h, hs]

/-- `H` in no site variables is the constant series one. -/
private theorem H_zero {n : ℕ} (a : A) : H (n := n) 0 a = 1 := by
  classical
  ext d
  by_cases h : d = 0 <;> simp [coeff_H, h, MvPowerSeries.coeff_one]

/-- Splitting off the last variable of `H` gives its geometric series. -/
private theorem H_step {n : ℕ} (a : A) (i : Fin n) :
    H (i.val + 1) a = H i.val a * geom a i := by
  apply (lin_unit a i).mul_left_cancel
  rw [clear_H, mul_left_comm, lin_geom, mul_one]

/-- Apply a coefficient-linear map to all coefficients of a site series. -/
private noncomputable def lift {n : ℕ} (l : A[X] →ₗ[A] A) (F : MvPowerSeries (Fin n) A[X]) :
    MvPowerSeries (Fin n) A := fun d => l (MvPowerSeries.coeff d F)

/-- A lifted map respects addition and subtraction. -/
private theorem lift_sub {n : ℕ} (l : A[X] →ₗ[A] A)
    (F G : MvPowerSeries (Fin n) A[X]) : lift l (F - G) = lift l F - lift l G := by
  ext d
  exact map_sub l _ _

/-- The coefficientwise residue is linear over the site series with no residue variable. -/
private theorem lift_mul {n : ℕ} (l : A[X] →ₗ[A] A)
    (F : MvPowerSeries (Fin n) A) (G : MvPowerSeries (Fin n) A[X]) :
    lift l (MvPowerSeries.map Polynomial.C F * G) = F * lift l G := by
  ext d
  change l (MvPowerSeries.coeff d (MvPowerSeries.map Polynomial.C F * G)) = _
  simp only [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_map, map_sum]
  apply sum_congr rfl
  intro p _
  change l (algebraMap A A[X] (MvPowerSeries.coeff p.1 F) * MvPowerSeries.coeff p.2 G) = _
  rw [← Algebra.smul_def, map_smul]
  rfl

/-- Reindexing sites commutes with a coefficientwise residue. -/
private theorem lift_rename {n : ℕ} (l : A[X] →ₗ[A] A) (e : Equiv.Perm (Fin n))
    (F : MvPowerSeries (Fin n) A[X]) :
    lift l (MvPowerSeries.rename e F) = MvPowerSeries.rename e (lift l F) := by
  ext d
  change l (MvPowerSeries.coeff d (MvPowerSeries.rename e F)) =
    MvPowerSeries.coeff d (MvPowerSeries.rename e (lift l F))
  rw [MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename, map_sum]
  rfl

/-- Constant factors in the coefficient ring pull through the residue. -/
private theorem lift_C_mul {n : ℕ} (l : A[X] →ₗ[A] A) (a : A)
    (G : MvPowerSeries (Fin n) A[X]) :
    lift l (MvPowerSeries.C (Polynomial.C a) * G) = MvPowerSeries.C a * lift l G := by
  simpa using lift_mul l (MvPowerSeries.C a) G

/-- The residue of a constant site series is the constant series of the residue. -/
private theorem lift_C {n : ℕ} (l : A[X] →ₗ[A] A) (p : A[X]) :
    lift (n := n) l (MvPowerSeries.C p) = MvPowerSeries.C (l p) := by
  ext d
  change l (MvPowerSeries.coeff d (MvPowerSeries.C p)) = _
  by_cases h : d = 0 <;> simp [MvPowerSeries.coeff_C, h]

/-- A power of the residue variable has the specified residue. -/
private theorem residue_X_pow (b : ℕ) (a : Fin (b + 1) → A) (d : ℕ) :
    residueUnivariate b a (Polynomial.X ^ d) = residuePower b a d := by
  have h := Polynomial.C_mul_X_pow_eq_monomial (a := (1 : A)) (n := d)
  rw [map_one, one_mul] at h
  rw [h, residueUnivariate_monomial, one_mul]

/-- A residue in a single root is evaluation at that root. -/
private theorem residue_one (a : A) (p : A[X]) :
    residueUnivariate 0 (fun _ => a) p = p.eval a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | monomial d c =>
    rw [residueUnivariate_monomial, residuePower_of_le _ (Nat.zero_le _),
      Polynomial.eval_monomial, Nat.sub_zero]
    congr 1
    classical
    simp only [MvPolynomial.hsymm, map_sum, map_multiset_prod, Multiset.map_map,
      Function.comp_def, MvPolynomial.eval_X]
    exact Fintype.sum_unique (fun s : Sym (Fin 1) d => (s.val.map (fun _ => a)).prod) |>.trans
      (by rw [Sym.eq_replicate_of_subsingleton 0 default]; simp)

/-- Evaluation of a univariate polynomial at a formal site variable. -/
private noncomputable def seriesAt {n : ℕ} (i : Fin n) : A[X] →+* MvPowerSeries (Fin n) A :=
  Polynomial.eval₂RingHom MvPowerSeries.C (MvPowerSeries.X i)

/-- A geometric series satisfies its usual shift equation. -/
private theorem geom_shift {n : ℕ} (i : Fin n) (z : A) :
    (MvPowerSeries.C z * MvPowerSeries.X i) * geom z i = geom z i - 1 := by
  have h := lin_geom z i
  rw [lin, sub_mul, one_mul] at h
  apply eq_sub_of_add_eq
  rw [add_comm, ← sub_eq_iff_eq_add.mp h]

/-- Shifting a power of `z` through the geometric series changes only its constant term. -/
private theorem lift_shift {n b d : ℕ} (i : Fin n) (a : Fin (b + 1) → A) :
    MvPowerSeries.X i * lift (residueUnivariate b a)
      (MvPowerSeries.C (Polynomial.X ^ (d + 1)) * geom Polynomial.X i) =
    lift (residueUnivariate b a) (MvPowerSeries.C (Polynomial.X ^ d) * geom Polynomial.X i) -
      MvPowerSeries.C (residuePower b a d) := by
  rw [← lift_mul, MvPowerSeries.map_X, ← residue_X_pow, ← lift_C, ← lift_sub]
  congr 1
  calc
    _ = MvPowerSeries.C (Polynomial.X ^ d) *
        ((MvPowerSeries.C Polynomial.X * MvPowerSeries.X i) * geom Polynomial.X i) := by
      rw [pow_succ, map_mul]
      ring
    _ = _ := by rw [geom_shift, mul_sub, mul_one]

/-- The top power of a one-site geometric series gives the reciprocal tail product. -/
private theorem lift_top {n : ℕ} (i : Fin n) (a : ℕ → A) (b : ℕ) :
    (∏ k ∈ range (b + 1), lin (a k) i) *
      lift (residueUnivariate b (fun k => a k.val))
        (MvPowerSeries.C (Polynomial.X ^ b) * geom Polynomial.X i) = 1 := by
  induction b with
  | zero =>
    simp only [zero_add, prod_range_one, pow_zero, map_one, one_mul]
    have hmap : lift (n := n) (residueUnivariate 0 (fun k => a k.val)) =
        MvPowerSeries.map (Polynomial.evalRingHom (a 0)) := by
      funext G
      ext d
      change residueUnivariate 0 (fun k => a k.val) (MvPowerSeries.coeff d G) = _
      rw [MvPowerSeries.coeff_map]
      have hh : (fun k : Fin 1 => a k.val) = fun _ => a 0 := by
        funext k
        rw [Fin.fin_one_eq_zero k]
        rfl
      rw [hh]
      exact residue_one (a 0) (MvPowerSeries.coeff d G)
    rw [hmap]
    have h := congrArg (MvPowerSeries.map (Polynomial.evalRingHom (a 0))) (lin_geom Polynomial.X i)
    have heval : Polynomial.evalRingHom (a 0) Polynomial.X = a 0 := Polynomial.eval_X
    simpa only [lin, map_mul, map_sub, map_one, MvPowerSeries.map_X, MvPowerSeries.map_C,
      heval] using h
  | succ b ih =>
    let last := a (b + 1)
    let ρ := residueUnivariate (b + 1) (fun k => a k.val)
    let F (d : ℕ) : MvPowerSeries (Fin n) A[X] :=
      MvPowerSeries.C (Polynomial.X ^ d) * geom Polynomial.X i
    have hshift : MvPowerSeries.X i * lift ρ (F (b + 1)) = lift ρ (F b) := by
      rw [lift_shift i (fun k : Fin (b + 1 + 1) => a k.val),
        residuePower_of_lt _ (Nat.lt_succ_self b), map_zero, sub_zero]
    have hcancel : lin last i * lift ρ (F (b + 1)) =
        lift (residueUnivariate b (fun k => a k.val)) (F b) := by
      rw [lin, sub_mul, one_mul, mul_assoc, hshift, ← lift_C_mul, ← lift_sub]
      have hF : F (b + 1) - MvPowerSeries.C (Polynomial.C last) * F b =
          MvPowerSeries.C (Polynomial.X - Polynomial.C last) * F b := by
        simp only [F, pow_succ', map_mul, map_sub]
        ring
      rw [hF]
      ext e
      change ρ (MvPowerSeries.coeff e (MvPowerSeries.C (Polynomial.X - Polynomial.C last) *
        F b)) = residueUnivariate b (fun k => a k.val) (MvPowerSeries.coeff e (F b))
      rw [MvPowerSeries.coeff_C_mul]
      exact residue_cancel (fun k : Fin (b + 2) => a k.val) (MvPowerSeries.coeff e (F b))
    rw [prod_range_succ, mul_assoc, hcancel, ih]

/-- Below the cutoff the shift has no constant term. -/
private theorem lift_lower {n : ℕ} (i : Fin n) (a : ℕ → A) {b d : ℕ} (hd : d ≤ b) :
    lift (residueUnivariate b (fun k => a k.val))
      (MvPowerSeries.C (Polynomial.X ^ (b - d)) * geom Polynomial.X i) =
    MvPowerSeries.X i ^ d * lift (residueUnivariate b (fun k => a k.val))
      (MvPowerSeries.C (Polynomial.X ^ b) * geom Polynomial.X i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd' : d ≤ b := by omega
    have hd'' : b - (d + 1) + 1 = b - d := by omega
    have h := lift_shift i (fun k : Fin (b + 1) => a k.val) (d := b - (d + 1))
    rw [hd'', residuePower_of_lt _ (by omega), map_zero, sub_zero, ih hd'] at h
    rw [← h, pow_succ', mul_assoc]

/-- The base case: a single-site extraction, after clearing the entire tail product. -/
private theorem lift_first {n : ℕ} (i : Fin n) (a : ℕ → A) (b : ℕ) (f : A[X])
    (hf : f.natDegree ≤ b) :
    (∏ k ∈ range (b + 1), lin (a k) i) *
      lift (residueUnivariate b (fun k => a k.val))
        (MvPowerSeries.C (f.reflect b) * geom Polynomial.X i) = seriesAt i f := by
  classical
  let ρ := residueUnivariate b (fun k => a k.val)
  let F : A[X] →+ MvPowerSeries (Fin n) A := {
    toFun p := lift ρ (MvPowerSeries.C (p.reflect b) * geom Polynomial.X i)
    map_zero' := by
      ext e
      change ρ (MvPowerSeries.coeff e (MvPowerSeries.C ((0 : A[X]).reflect b) *
        geom Polynomial.X i)) = _
      simp [Polynomial.reflect]
    map_add' := by
      intro p q
      ext e
      change ρ (MvPowerSeries.coeff e (MvPowerSeries.C ((p + q).reflect b) *
        geom Polynomial.X i)) = _
      simp only [Polynomial.reflect_add, map_add, add_mul]
      rfl }
  change _ * F f = _
  conv_lhs => arg 2; rw [f.as_sum_range_C_mul_X_pow]
  conv_rhs => arg 2; rw [f.as_sum_range_C_mul_X_pow]
  rw [map_sum, mul_sum, map_sum]
  apply sum_congr rfl
  intro d hd
  have hdb : d ≤ b := by have := mem_range.mp hd; omega
  have hF : F (Polynomial.C (f.coeff d) * Polynomial.X ^ d) =
      MvPowerSeries.C (f.coeff d) * lift ρ
        (MvPowerSeries.C (Polynomial.X ^ (b - d)) * geom Polynomial.X i) := by
    dsimp only [F, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le hdb, map_mul, mul_assoc, lift_C_mul]
  rw [hF]
  change _ * (MvPowerSeries.C (f.coeff d) * lift (residueUnivariate b (fun k => a k.val))
    (MvPowerSeries.C (Polynomial.X ^ (b - d)) * geom Polynomial.X i)) = _
  rw [lift_lower i a hdb]
  have hEval : seriesAt i (Polynomial.C (f.coeff d) * Polynomial.X ^ d) =
      MvPowerSeries.C (f.coeff d) * MvPowerSeries.X i ^ d := by
    simp only [seriesAt, map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
  rw [hEval]
  calc
    _ = (MvPowerSeries.C (f.coeff d) * MvPowerSeries.X i ^ d) *
        ((∏ k ∈ range (b + 1), lin (a k) i) *
          lift ρ (MvPowerSeries.C (Polynomial.X ^ b) * geom Polynomial.X i)) := by ac_rfl
    _ = _ := by rw [lift_top, mul_one]

/-- The difference of distinct formal site variables is regular over any coefficient ring. -/
private theorem site_sub_cancel {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {P Q : MvPowerSeries (Fin n) A}
    (h : (MvPowerSeries.X i - MvPowerSeries.X j) * P =
      (MvPowerSeries.X i - MvPowerSeries.X j) * Q) : P = Q := by
  classical
  have hm : MvPowerSeries.X i * (P - Q) = MvPowerSeries.X j * (P - Q) := by
    apply sub_eq_zero.mp
    rw [← sub_mul, mul_sub, h, sub_self]
  have hz (d : Fin n →₀ ℕ) : MvPowerSeries.coeff d (P - Q) = 0 := by
    generalize hk : d i = k
    induction k using Nat.strong_induction_on generalizing d with
    | ind k ih =>
      have hh := congrArg (MvPowerSeries.coeff (Finsupp.single j 1 + d)) hm
      change MvPowerSeries.coeff _ (MvPowerSeries.monomial (Finsupp.single i 1) 1 * (P - Q)) =
        MvPowerSeries.coeff _ (MvPowerSeries.monomial (Finsupp.single j 1) 1 * (P - Q)) at hh
      rw [MvPowerSeries.coeff_add_monomial_mul] at hh
      simp only [MvPowerSeries.coeff_monomial_mul, one_mul] at hh
      rw [← hh]
      split_ifs with hle
      · apply ih _ _ _ rfl
        have hh' := hle i
        simp [hij, Finsupp.add_apply, hk] at hh' ⊢
        omega
      · rfl
  apply sub_eq_zero.mp
  ext d
  rw [hz, map_zero]

/-- Renaming sites transports a linear factor. -/
private theorem rename_lin {n : ℕ} (e : Equiv.Perm (Fin n)) (a : A) (i : Fin n) :
    MvPowerSeries.rename e (lin a i) = lin a (e i) := by
  simp [lin]

/-- Renaming sites transports the geometric series. -/
private theorem rename_geom {n : ℕ} (e : Equiv.Perm (Fin n)) (a : A) (i : Fin n) :
    MvPowerSeries.rename e (geom a i) = geom a (e i) := by
  apply (lin_unit a (e i)).mul_left_cancel
  rw [lin_geom, ← rename_lin e a i, ← map_mul, lin_geom, map_one]

/-- A substitution which fixes the first `k` sites fixes `H_k`. -/
private theorem rename_H_fixed {n k : ℕ} (hk : k ≤ n) (e : Equiv.Perm (Fin n)) (a : A)
    (he : ∀ i : Fin n, i.val < k → e i = i) :
    MvPowerSeries.rename e (H k a) = H k a := by
  induction k with
  | zero => simp [H_zero]
  | succ k ih =>
    let i : Fin n := ⟨k, by omega⟩
    change MvPowerSeries.rename e (H (i.val + 1) a) = H (i.val + 1) a
    rw [H_step, map_mul, rename_geom, he i (by simp [i]), ih (by omega)]
    exact fun j hj => he j (by omega)

/-- The two-variable rational identity used in the induction step, with no division. -/
private theorem geom_cross {n : ℕ} (a : A) (i j : Fin n) :
    lin (Polynomial.C a) i * geom Polynomial.X i -
      lin (Polynomial.C a) j * geom Polynomial.X j =
    (MvPowerSeries.X i - MvPowerSeries.X j) *
      MvPowerSeries.C (Polynomial.X - Polynomial.C a) *
      (geom Polynomial.X i * geom Polynomial.X j) := by
  apply ((lin_unit (Polynomial.X : A[X]) i).mul (lin_unit (Polynomial.X : A[X]) j)).mul_left_cancel
  calc
    _ = lin (Polynomial.C a) i * lin Polynomial.X j -
          lin (Polynomial.C a) j * lin Polynomial.X i := by
      rw [mul_sub]
      have h₁ : (lin Polynomial.X i * lin Polynomial.X j) *
          (lin (Polynomial.C a) i * geom Polynomial.X i) =
          (lin Polynomial.X i * geom Polynomial.X i) *
            (lin (Polynomial.C a) i * lin Polynomial.X j) := by ac_rfl
      have h₂ : (lin Polynomial.X i * lin Polynomial.X j) *
          (lin (Polynomial.C a) j * geom Polynomial.X j) =
          (lin Polynomial.X j * geom Polynomial.X j) *
            (lin (Polynomial.C a) j * lin Polynomial.X i) := by ac_rfl
      rw [h₁, h₂, lin_geom, lin_geom, one_mul, one_mul]
    _ = (MvPowerSeries.X i - MvPowerSeries.X j) *
        MvPowerSeries.C (Polynomial.X - Polynomial.C a) := by
      simp only [lin, map_sub]
      ring
    _ = _ := by
      symm
      calc
        _ = (lin Polynomial.X i * geom Polynomial.X i) *
            (lin Polynomial.X j * geom Polynomial.X j) *
            ((MvPowerSeries.X i - MvPowerSeries.X j) *
              MvPowerSeries.C (Polynomial.X - Polynomial.C a)) := by ac_rfl
        _ = _ := by simp only [lin_geom, one_mul]

/-- The effect of a single adjacent divided difference on the normalized residue. -/
private theorem lift_step {n b : ℕ} (i j : Fin n) (hj : j.val = i.val + 1)
    (a : Fin (b + 2) → A) (p : A[X]) :
    let F := lift (residueUnivariate (b + 1) a)
      (MvPowerSeries.C p * H (i.val + 1) Polynomial.X)
    let G := lift (residueUnivariate b (a ∘ Fin.castSucc))
      (MvPowerSeries.C p * H (j.val + 1) Polynomial.X)
    (MvPowerSeries.X i - MvPowerSeries.X j) * G =
      lin (a (Fin.last (b + 1))) i * F -
        lin (a (Fin.last (b + 1))) j * MvPowerSeries.rename (Equiv.swap i j) F := by
  dsimp only
  let ρ := residueUnivariate (b + 1) a
  let v := a (Fin.last (b + 1))
  let e := Equiv.swap i j
  have he : ∀ k : Fin n, k.val < i.val → e k = k := by
    intro k hk
    exact Equiv.swap_apply_of_ne_of_ne
      (fun h => (Nat.ne_of_lt hk) (congrArg Fin.val h))
      (fun h => (Nat.ne_of_lt (show k.val < j.val by omega)) (congrArg Fin.val h))
  have hl (k : Fin n) : MvPowerSeries.map Polynomial.C (lin v k) = lin (Polynomial.C v) k := by
    simp only [lin, map_one, map_sub, map_mul, MvPowerSeries.map_C, MvPowerSeries.map_X]
  have hx : MvPowerSeries.map (σ := Fin n) Polynomial.C
      (MvPowerSeries.X i - MvPowerSeries.X j : MvPowerSeries (Fin n) A) =
      MvPowerSeries.X i - MvPowerSeries.X j := by simp
  rw [← lift_rename, map_mul, MvPowerSeries.rename_C, H_step Polynomial.X i, map_mul,
    rename_H_fixed (Nat.le_of_lt i.isLt) e Polynomial.X he, rename_geom,
    show e i = j from Equiv.swap_apply_left i j,
    ← lift_mul ρ (lin v i), ← lift_mul ρ (lin v j), ← lift_sub,
    hl, hl, ← lift_mul, hx]
  have hH : H (j.val + 1) (Polynomial.X : A[X]) =
      H i.val Polynomial.X * (geom Polynomial.X i * geom Polynomial.X j) := by
    rw [H_step Polynomial.X j, hj, H_step Polynomial.X i, mul_assoc]
  rw [hH]
  let B : MvPowerSeries (Fin n) A[X] := MvPowerSeries.C p * H i.val Polynomial.X
  let T : MvPowerSeries (Fin n) A[X] := MvPowerSeries.X i - MvPowerSeries.X j
  let Z : MvPowerSeries (Fin n) A[X] := MvPowerSeries.C (Polynomial.X - Polynomial.C v)
  let U := geom (Polynomial.X : A[X]) i
  let V := geom (Polynomial.X : A[X]) j
  change lift _ (T * (MvPowerSeries.C p * (H i.val Polynomial.X * (U * V)))) =
    lift ρ (lin (Polynomial.C v) i * (MvPowerSeries.C p * (H i.val Polynomial.X * U)) -
      lin (Polynomial.C v) j * (MvPowerSeries.C p * (H i.val Polynomial.X * V)))
  have hfac : lin (Polynomial.C v) i * (MvPowerSeries.C p * (H i.val Polynomial.X * U)) -
      lin (Polynomial.C v) j * (MvPowerSeries.C p * (H i.val Polynomial.X * V)) =
      Z * (T * (MvPowerSeries.C p * (H i.val Polynomial.X * (U * V)))) := by
    calc
      _ = B * (lin (Polynomial.C v) i * U - lin (Polynomial.C v) j * V) := by
        rw [mul_sub]
        dsimp only [B]
        ac_rfl
      _ = _ := by
        rw [geom_cross, ← mul_assoc (MvPowerSeries.C p) (H i.val Polynomial.X) (U * V)]
        change B * (T * Z * (U * V)) = Z * (T * (B * (U * V)))
        ac_rfl
  rw [hfac]
  ext d
  change residueUnivariate b (a ∘ Fin.castSucc) (MvPowerSeries.coeff d _) =
    ρ (MvPowerSeries.coeff d (MvPowerSeries.C (Polynomial.X - Polynomial.C v) * _))
  rw [MvPowerSeries.coeff_C_mul, residue_cancel]

/-- The inclusion of site polynomials in their formal power series ring. -/
private noncomputable abbrev up {n : ℕ} : MvPolynomial (Fin n) A →+*
    MvPowerSeries (Fin n) A := MvPolynomial.coeToMvPowerSeries.ringHom

/-- The difference of distinct site variables is also regular in site polynomials. -/
private theorem poly_sub_cancel {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {F G : MvPolynomial (Fin n) A}
    (h : (MvPolynomial.X i - MvPolynomial.X j) * F =
      (MvPolynomial.X i - MvPolynomial.X j) * G) : F = G := by
  apply MvPolynomial.coe_injective
  apply site_sub_cancel hij
  simpa only [map_mul, map_sub, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_X] using
    congrArg (up (A := A) (n := n)) h

/-- Symmetric factors pass through the polynomial divided difference. -/
private theorem dd_mul_fixed {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (F G : MvPolynomial (Fin n) A) (hG : MvPolynomial.rename (Equiv.swap i j) G = G) :
    dividedDifference i j (F * G) = dividedDifference i j F * G := by
  apply poly_sub_cancel hij
  rw [mul_dividedDifference hij, map_mul, hG, ← mul_assoc, mul_dividedDifference hij, sub_mul]

/-- The chain at the next step applies one additional divided difference on the left. -/
private theorem chain_succ {n : ℕ} (i j : Fin n) (hj : j.val = i.val + 1)
    (F : MvPolynomial (Fin n) A) :
    chainDD j.val F = dividedDifference i j (chainDD i.val F) := by
  rw [hj, chainDD, List.range_succ, List.foldl_append]
  have h : i.val + 1 < n := hj ▸ j.isLt
  simp only [List.foldl_cons, dite_eq_left h, List.foldl_nil]
  rw [show (⟨i.val + 1, h⟩ : Fin n) = j from Fin.ext hj.symm]
  rfl

/-- Renaming a site in the root tail renames its single evaluation site. -/
private theorem rename_rootTail {n : ℕ} (e : Equiv.Perm (Fin n)) (a : ℕ → A)
    (r : ℕ) (i : Fin n) :
    MvPolynomial.rename e (rootTail a r i) = rootTail a r (e i) := by
  simp [rootTail]

/-- A root tail at a later site passes untouched through the preceding chain. -/
private theorem chain_mul_tail {n : ℕ} (k : ℕ) (j : Fin n) (hk : k < j.val)
    (a : ℕ → A) (r : ℕ) (F : MvPolynomial (Fin n) A) :
    chainDD k (F * rootTail a r j) = chainDD k F * rootTail a r j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let i : Fin n := ⟨k, by omega⟩
    let l : Fin n := ⟨k + 1, by omega⟩
    have hil : i ≠ l := fun h => by have := congrArg Fin.val h; simp [i, l] at this
    have hji : j ≠ i := fun h => by have := congrArg Fin.val h; simp [i] at this; omega
    have hjl : j ≠ l := fun h => by have := congrArg Fin.val h; simp [l] at this; omega
    change chainDD l.val _ = chainDD l.val F * _
    rw [chain_succ i l rfl, chain_succ i l rfl, ih (by omega), dd_mul_fixed hil]
    rw [rename_rootTail, Equiv.swap_apply_of_ne_of_ne hji hjl]

/-- On passing to the next bond, a new factor is inserted at the new rightmost site. -/
private theorem chainInput_succ {n : ℕ} (i j : Fin n) (hj : j.val = i.val + 1)
    (a : ℕ → A) (f : A[X]) :
    chainInput j a f = chainInput i a f * rootTail a j.val j := by
  have h : i.val + 1 < n := hj ▸ j.isLt
  have he : j = (⟨i.val + 1, h⟩ : Fin n) := Fin.ext hj
  subst j
  rw [chainInput, Fin.prod_univ_castSucc, chainInput, mul_assoc]
  rfl

/-- Removing the first root of a tail leaves its linear factor times the shorter tail. -/
private theorem rootTail_succ {n r : ℕ} (hr : r < n) (a : ℕ → A) (i : Fin n) :
    rootTail a r i = (1 - MvPolynomial.C (a (r + 1)) * MvPolynomial.X i) *
      rootTail a (r + 1) i := by
  have hs : Ioc r n = insert (r + 1) (Ioc (r + 1) n) := by
    ext k
    simp only [mem_Ioc, mem_insert]
    omega
  unfold rootTail
  rw [hs, prod_insert (by simp)]

/-- The last two factors of the new denominator are tails of the same root family. -/
private theorem den_succ {n : ℕ} (i j : Fin n) (hj : j.val = i.val + 1) (a : ℕ → A) :
    chainDenominator j a = rootTail a j.val j *
      ((∏ k : Fin i.val, rootTail a (k.val + 1) (⟨k.val, by omega⟩ : Fin n)) *
        rootTail a j.val i) := by
  have h : i.val + 1 < n := hj ▸ j.isLt
  have he : j = (⟨i.val + 1, h⟩ : Fin n) := Fin.ext hj
  subst j
  rw [chainDenominator, Fin.prod_univ_castSucc]
  rfl

/-- The denominators before and after the next bond differ just by a single linear factor. -/
private theorem den_step {n : ℕ} (i j : Fin n) (hj : j.val = i.val + 1) (a : ℕ → A) :
    up (chainDenominator i a) * up (rootTail a j.val j) =
      up (chainDenominator j a) * lin (a j.val) i := by
  rw [den_succ i j hj, chainDenominator, rootTail_succ i.isLt a i]
  simp only [map_mul, map_sub, map_one, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.coe_C, MvPolynomial.coe_X]
  rw [lin, hj]
  ac_rfl

/-- The shorter tails at the two new sites form a symmetric factor. -/
private theorem den_swap {n : ℕ} (i j : Fin n) (hj : j.val = i.val + 1) (a : ℕ → A) :
    MvPowerSeries.rename (Equiv.swap i j) (up (chainDenominator j a)) =
      up (chainDenominator j a) := by
  rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPowerSeries.rename_coe]
  congr 1
  let S := ∏ k : Fin i.val, rootTail a (k.val + 1) (⟨k.val, by omega⟩ : Fin n)
  have hfix : MvPolynomial.rename (Equiv.swap i j) S = S := by
    dsimp only [S]
    rw [map_prod]
    apply prod_congr rfl
    intro k _
    have hki : (⟨k.val, by omega⟩ : Fin n) ≠ i := fun h =>
      (Nat.ne_of_lt k.isLt) (congrArg Fin.val h)
    have hkj : (⟨k.val, by omega⟩ : Fin n) ≠ j := fun h =>
      (Nat.ne_of_lt (show k.val < j.val by have := k.isLt; omega)) (congrArg Fin.val h)
    rw [rename_rootTail, Equiv.swap_apply_of_ne_of_ne hki hkj]
  rw [den_succ i j hj]
  change MvPolynomial.rename (Equiv.swap i j) (rootTail a j.val j * (S * rootTail a j.val i)) = _
  rw [map_mul, map_mul, rename_rootTail, Equiv.swap_apply_right, rename_rootTail,
    Equiv.swap_apply_left, hfix]
  ac_rfl

/-- The two forms of indexing the complete root tail give the same product. -/
private theorem rootTail_zero {n : ℕ} (a : ℕ → A) (i : Fin n) :
    up (rootTail a 0 i) = ∏ k ∈ range n, lin (a (n - k)) i := by
  rw [rootTail, map_prod]
  symm
  refine prod_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_range] at hk
    exact mem_Ioc.mpr ⟨by omega, Nat.sub_le _ _⟩
  · intro k hk l hl hkl
    simp only [mem_range] at hk hl
    omega
  · intro h hh
    simp only [mem_Ioc] at hh
    exact ⟨n - h, mem_range.mpr (by omega), by omega⟩
  · intro k _
    simp [lin, MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_mul, map_one]

/-- Connecting the first-site extraction to the numerator and denominator in the statement. -/
private theorem dd_first {n : ℕ} (i : Fin n) (hi : i.val = 0) (a : ℕ → A) (f : A[X])
    (hf : f.natDegree ≤ n - 1) :
    up (chainDD i.val (chainInput i a f)) = up (chainDenominator i a) * ddRhs n i.val a f := by
  have hQ : chainDenominator i a = rootTail a 0 i := by simp [chainDenominator, hi]
  have hF : chainInput i a f = f.eval₂ MvPolynomial.C (MvPolynomial.X i) := by
    simp [chainInput, hi, show (⟨0, Nat.zero_lt_of_lt i.isLt⟩ : Fin n) = i from Fin.ext hi.symm]
  rw [hF, hQ, rootTail_zero, hi]
  have hn : n - 1 + 1 = n := by have := i.isLt; omega
  have he : up (f.eval₂ MvPolynomial.C (MvPolynomial.X i)) = seriesAt i f := by
    rw [Polynomial.hom_eval₂]
    have hC : (up (n := n)).comp (MvPolynomial.C : A →+* MvPolynomial (Fin n) A) =
        MvPowerSeries.C := RingHom.ext MvPolynomial.coe_C
    rw [hC]
    simp [seriesAt, Polynomial.coe_eval₂RingHom]
  change up (f.eval₂ MvPolynomial.C (MvPolynomial.X i)) = _
  rw [he]
  have hH : H (n := n) 1 (Polynomial.X : A[X]) = geom Polynomial.X i := by
    simpa only [hi, H_zero, one_mul, zero_add] using H_step (Polynomial.X : A[X]) i
  unfold ddRhs
  rw [Nat.sub_zero, hH]
  change _ = (∏ k ∈ range n, lin (a (n - k)) i) * lift
    (residueUnivariate (n - 1) (fun k => a (n - k.val)))
    (MvPowerSeries.C (f.reflect (n - 1)) * geom Polynomial.X i)
  simpa only [hn] using (lift_first i (fun k => a (n - k)) (n - 1) f hf).symm

/-- The residue recurrence with the precise cutoff and root order used in `ddRhs`. -/
private theorem dd_next {n : ℕ} (i j : Fin n) (hj : j.val = i.val + 1)
    (a : ℕ → A) (f : A[X]) :
    (MvPowerSeries.X i - MvPowerSeries.X j) * ddRhs n j.val a f =
      lin (a j.val) i * ddRhs n i.val a f -
        lin (a j.val) j * MvPowerSeries.rename (Equiv.swap i j) (ddRhs n i.val a f) := by
  have hji : n - 1 - i.val = (n - 1 - j.val) + 1 := by have := j.isLt; omega
  have hlast : n - ((n - 1 - j.val) + 1) = j.val := by have := j.isLt; omega
  let Rhs (k b : ℕ) : MvPowerSeries (Fin n) A := lift
    (residueUnivariate b (fun h => a (n - h.val)))
    (MvPowerSeries.C (f.reflect (n - 1)) * H (k + 1) Polynomial.X)
  change (MvPowerSeries.X i - MvPowerSeries.X j) * Rhs j.val (n - 1 - j.val) =
    lin (a j.val) i * Rhs i.val (n - 1 - i.val) -
      lin (a j.val) j * MvPowerSeries.rename (Equiv.swap i j) (Rhs i.val (n - 1 - i.val))
  rw [hji]
  simpa only [Rhs, Function.comp_def, Fin.val_castSucc, Fin.val_last, hlast] using
    lift_step i j hj (fun k : Fin ((n - 1 - j.val) + 2) => a (n - k.val)) (f.reflect (n - 1))

/-- The denominator in Lemma 3.4 is invertible as a formal power series in the sites. -/
theorem chainDenominator_isUnit {n : ℕ} (r : Fin n) (a : ℕ → A) :
    IsUnit (chainDenominator r a : MvPowerSeries (Fin n) A) := by
  apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
  change IsUnit (MvPowerSeries.constantCoeff (up (chainDenominator r a)))
  simp only [chainDenominator, rootTail, map_mul, map_prod, map_sub, map_one,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X,
    MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, mul_zero, sub_zero,
    prod_const_one, one_mul, isUnit_one]

/-- Lemma 3.4 of the paper, after clearing the formal denominator with constant term one.
The coefficients of `f` lie in `A`, independent of all site variables. The bound on its
univariate degree is exactly the bound needed for the reflection at `n - 1`. This includes
the paper's range `1 ≤ r.val ≤ n - 2`, and also the two endpoint values of `r`. -/
theorem chainDD_residue {n : ℕ} (r : Fin n) (a : ℕ → A) (f : A[X])
    (hf : f.natDegree ≤ n - 1) :
    (chainDD r.val (chainInput r a f) : MvPowerSeries (Fin n) A) =
      (chainDenominator r a : MvPowerSeries (Fin n) A) * ddRhs n r.val a f := by
  change up (chainDD r.val (chainInput r a f)) = up (chainDenominator r a) * ddRhs n r.val a f
  generalize h : r.val = k
  induction k generalizing r with
  | zero => simpa only [h] using dd_first r h a f hf
  | succ k ih =>
    let i : Fin n := ⟨k, by have := r.isLt; omega⟩
    have hr : r.val = i.val + 1 := h
    have hir : i ≠ r := fun e => by have := congrArg Fin.val e; omega
    rw [← h, chainInput_succ i r hr, chain_succ i r hr, chain_mul_tail i.val r (by omega)]
    let F := chainDD i.val (chainInput i a f) * rootTail a r.val r
    change up (dividedDifference i r F) = up (chainDenominator r a) * ddRhs n r.val a f
    apply site_sub_cancel hir
    have hnum : (MvPowerSeries.X i - MvPowerSeries.X r) * up (dividedDifference i r F) =
        up F - MvPowerSeries.rename (Equiv.swap i r) (up F) := by
      simpa only [map_mul, map_sub, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_X, MvPowerSeries.rename_coe] using
        congrArg (up (n := n) (A := A)) (mul_dividedDifference hir F)
    have hu : up F = up (chainDenominator r a) * (lin (a r.val) i * ddRhs n i.val a f) := by
      rw [show F = chainDD i.val (chainInput i a f) * rootTail a r.val r from rfl,
        map_mul, ih i rfl]
      rw [mul_right_comm, den_step i r hr, mul_assoc]
    rw [hnum, hu, map_mul, map_mul, den_swap i r hr, rename_lin,
      Equiv.swap_apply_left, ← mul_sub, ← dd_next i r hr]
    ac_rfl

end DividedDifference

end TasepSchubert
