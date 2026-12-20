/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Relation
import TasepSchubert.Attr
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# Fixed vectors of stochastic matrices

Replace one row of `1 - P` by a normalization functional. For a nonnegative matrix whose
columns sum to one, a maximum principle proves that the mass normalization is invertible,
provided every state can reach the replaced row. The normalized vector has positive entry
there, so the matrix for normalization by that entry is also invertible.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace TasepSchubert.Exchange

variable {I K : Type*} [Fintype I]

section Normalization

variable [DecidableEq I]

/-- The matrix for a fixed vector, with one equation replaced by a normalization row. -/
def fixedMatrix [Ring K] (P : Matrix I I K) (o : I) (row : I → K) : Matrix I I K :=
  fun i j => if i = o then row j else (1 - P) i j

/-- The replaced row computes the dot product with the normalization row. -/
theorem fixedMatrix_mulVec [Ring K] (P : Matrix I I K) (o : I) (row f : I → K) (i : I) :
    (fixedMatrix P o row *ᵥ f) i = if i = o then ∑ j, row j * f j else f i - (P *ᵥ f) i := by
  by_cases hi : i = o
  · simp [Matrix.mulVec_apply_eq_sum, fixedMatrix, hi]
  · have he : (fixedMatrix P o row *ᵥ f) i = ((1 - P) *ᵥ f) i := by
      simp [Matrix.mulVec_apply_eq_sum, fixedMatrix, hi]
    rw [he, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, ite_eq_right hi]

end Normalization

/-- Column sums equal to one imply preservation of mass. -/
theorem sum_mulVec_of_colSum [CommRing K] (P : Matrix I I K)
    (hs : ∀ j, ∑ i, P i j = 1) (f : I → K) : ∑ i, (P *ᵥ f) i = ∑ i, f i := by
  simp only [Matrix.mulVec_apply_eq_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hs, one_mul]

/-- Nonvanishing of the mass-normalized determinant gives a unique mass-one fixed vector. -/
@[tasep_schubert "lem_exchange_matrix_solution"]
theorem existsUnique_fixed_mass [DecidableEq I] [Field K] (P : Matrix I I K) (o : I)
    (hs : ∀ j, ∑ i, P i j = 1) (hd : (fixedMatrix P o 1).det ≠ 0) :
    ∃! f : I → K, P *ᵥ f = f ∧ ∑ i, f i = 1 := by
  let M := fixedMatrix P o 1
  have hu : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hd
  obtain ⟨f, hf⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu (fun i => if i = o then 1 else 0)
  have hmass : ∑ i, f i = 1 := by
    simpa only [M, fixedMatrix_mulVec, eq_self, ite_true, Pi.one_apply, one_mul] using congrFun hf o
  have hfix : P *ᵥ f = f := by
    have hsum : ∑ i, (f i - (P *ᵥ f) i) = 0 := by
      rw [Finset.sum_sub_distrib, sum_mulVec_of_colSum P hs, sub_self]
    have hz (i : I) (hi : i ≠ o) : f i - (P *ᵥ f) i = 0 := by
      simpa only [M, fixedMatrix_mulVec, ite_eq_right hi] using congrFun hf i
    have ho : f o - (P *ᵥ f) o = 0 :=
      (Finset.sum_eq_single o (fun i _ => hz i) (fun h => (h (Finset.mem_univ o)).elim)).symm.trans
        hsum
    funext i
    by_cases hi : i = o
    · subst i
      exact (sub_eq_zero.mp ho).symm
    · exact (sub_eq_zero.mp (hz i hi)).symm
  refine ⟨f, ⟨hfix, hmass⟩, fun g ⟨hg, hm⟩ =>
    Matrix.mulVec_injective_iff_isUnit.mpr hu ?_⟩
  rw [hf]
  funext i
  simp [M, fixedMatrix_mulVec, hg, hm]

section Ordered

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A harmonic function at a maximum is also maximal at every positive successor. -/
private theorem harmonic_step {P : Matrix I I K} (hn : ∀ i j, 0 ≤ P i j)
    (hs : ∀ j, ∑ i, P i j = 1) {g : I → K} (hg : Pᵀ *ᵥ g = g)
    {j i : I} (hj : ∀ v, g v ≤ g j) (hij : 0 < P i j) : g i = g j := by
  have hzero : ∑ v, P v j * (g j - g v) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]
    change g j - (Pᵀ *ᵥ g) j = 0
    rw [hg, sub_self]
  have hh := (Finset.sum_eq_zero_iff_of_nonneg
    (fun v _ => mul_nonneg (hn v j) (sub_nonneg.mpr (hj v)))).mp hzero i (Finset.mem_univ i)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hij.ne')).symm

/-- The maximum of a harmonic function propagates along any positive path. -/
private theorem harmonic_path {P : Matrix I I K} (hn : ∀ i j, 0 ≤ P i j)
    (hs : ∀ j, ∑ i, P i j = 1) {g : I → K} (hg : Pᵀ *ᵥ g = g)
    {j i : I} (hj : ∀ v, g v ≤ g j)
    (hji : Relation.ReflTransGen (fun j i => 0 < P i j) j i) : g i = g j := by
  induction hji with
  | refl => rfl
  | tail _ hstep ih =>
    exact (harmonic_step hn hs hg (fun v => (hj v).trans_eq ih.symm) hstep).trans ih

/-- If every state can reach `o`, a harmonic function is constant. -/
private theorem harmonic_constant {P : Matrix I I K} (hn : ∀ i j, 0 ≤ P i j)
    (hs : ∀ j, ∑ i, P i j = 1) (o : I)
    (hr : ∀ j, Relation.ReflTransGen (fun j i => 0 < P i j) j o)
    {g : I → K} (hg : Pᵀ *ᵥ g = g) : ∀ i, g i = g o := by
  have hle (g : I → K) (hg : Pᵀ *ᵥ g = g) (i : I) : g i ≤ g o := by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ g ⟨o, Finset.mem_univ _⟩
    rw [harmonic_path hn hs hg (fun v => hj v (Finset.mem_univ _)) (hr j)]
    exact hj i (Finset.mem_univ _)
  exact fun i => le_antisymm (hle g hg i) (neg_le_neg_iff.mp (hle (-g) (by
    rw [Matrix.mulVec_neg, hg]) i))

/-- Positive reachability of the replaced row implies that the mass-normalized determinant
is nonzero. The proof uses the transpose: a scalar drift of a harmonic function must vanish
by considering its minimum and maximum. -/
@[tasep_schubert "lem_exchange_matrix_mass_det"]
theorem det_fixedMatrix_mass_ne_zero [DecidableEq I] {P : Matrix I I K} (o : I)
    (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ j, ∑ i, P i j = 1)
    (hr : ∀ j, Relation.ReflTransGen (fun j i => 0 < P i j) j o) :
    (fixedMatrix P o 1).det ≠ 0 := by
  let M := fixedMatrix P o 1
  have hker (f : I → K) (hf : Mᵀ *ᵥ f = 0) : f = 0 := by
    let g : I → K := fun i => if i = o then 0 else f i
    have hgo : g o = 0 := ite_eq_left rfl
    have hsum (j : I) : ∑ i, P i j * g i = f o + g j := by
      have ht (i : I) : M i j * f i =
          (if i = o then f o else 0) + (1 - P) i j * g i := by
        by_cases hi : i = o <;> simp [M, fixedMatrix, hi, g]
      have hz := congrFun hf j
      simp only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, ht, Pi.zero_apply,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hz
      have he : (∑ i, (1 - P) i j * g i) = g j - ∑ i, P i j * g i := by
        change ((1 - P)ᵀ *ᵥ g) j = g j - (Pᵀ *ᵥ g) j
        rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec]
        rfl
      rw [he] at hz
      linear_combination -hz
    have hbound (j : I) (hq : ∀ i, g i ≤ g j) : f o ≤ 0 := by
      have hh := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => mul_le_mul_of_nonneg_left (hq i) (hn i j))
      rw [hsum, ← Finset.sum_mul, hs, one_mul] at hh
      exact nonpos_of_add_le_left hh
    have hbound' (j : I) (hq : ∀ i, g j ≤ g i) : 0 ≤ f o := by
      have hh := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => mul_le_mul_of_nonneg_left (hq i) (hn i j))
      rw [hsum, ← Finset.sum_mul, hs, one_mul] at hh
      exact nonneg_of_le_add_left hh
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ g ⟨o, Finset.mem_univ _⟩
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ g ⟨o, Finset.mem_univ _⟩
    have ho : f o = 0 := le_antisymm (hbound _ fun i => hj i (Finset.mem_univ _))
      (hbound' _ fun i => hk i (Finset.mem_univ _))
    have hg : Pᵀ *ᵥ g = g := by
      funext j
      simpa only [Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply, ho, zero_add] using hsum j
    have hc := harmonic_constant hn hs o hr hg
    funext i
    by_cases hi : i = o
    · simpa [hi] using ho
    · simpa [g, hi, hgo] using hc i
  have hi : Function.Injective (Mᵀ.mulVec) := by
    intro f g he
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, he, sub_self]
  have hd : IsUnit (Mᵀ).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    exact hi
  simpa only [Matrix.det_transpose] using hd.ne_zero

/-- The mass-one fixed vector of a nonnegative matrix is nonnegative. -/
private theorem fixed_nonneg {P : Matrix I I K} (hn : ∀ i j, 0 ≤ P i j)
    (hs : ∀ j, ∑ i, P i j = 1) {f : I → K} (hf : P *ᵥ f = f) (hm : ∑ i, f i = 1)
    (hu : ∀ v : I → K, P *ᵥ v = v ∧ ∑ i, v i = 1 → v = f) : ∀ i, 0 ≤ f i := by
  let g : I → K := fun i => |f i|
  have hl (i : I) : g i ≤ (P *ᵥ g) i := by
    rw [show g i = |(P *ᵥ f) i| by rw [hf]]
    simp only [Matrix.mulVec_apply_eq_sum, g]
    simpa only [abs_mul, abs_of_nonneg (hn i _)] using
      (Finset.abs_sum_le_sum_abs (fun j => P i j * f j) Finset.univ)
  have hg : P *ᵥ g = g := by
    have hsum : ∑ i, ((P *ᵥ g) i - g i) = 0 := by
      rw [Finset.sum_sub_distrib, sum_mulVec_of_colSum P hs, sub_self]
    exact funext fun i => sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sub_nonneg.mpr (hl j))).mp hsum i (Finset.mem_univ i))
  let z := ∑ i, g i
  have hz : 0 < z := zero_lt_one.trans_le (hm ▸ Finset.sum_le_sum fun i _ => le_abs_self (f i))
  let v : I → K := fun i => g i * z⁻¹
  have hv : P *ᵥ v = v := by
    funext i
    simp only [Matrix.mulVec_apply_eq_sum, v, ← mul_assoc, ← Finset.sum_mul]
    rw [← Matrix.mulVec_apply_eq_sum, hg]
  have hvm : ∑ i, v i = 1 := by
    rw [show (∑ i, v i) = z * z⁻¹ from (Finset.sum_mul _ _ _).symm, mul_inv_cancel₀ hz.ne']
  rw [← hu v ⟨hv, hvm⟩]
  exact fun i => mul_nonneg (abs_nonneg _) (inv_nonneg.mpr hz.le)

/-- Every state can reach the replaced row, so its entry in the unique mass-one vector
is positive. Consequently the determinant for normalization at that entry is nonzero. -/
@[tasep_schubert "lem_exchange_matrix_entry_det"]
theorem det_fixedMatrix_entry_ne_zero [DecidableEq I] {P : Matrix I I K} (o : I)
    (hn : ∀ i j, 0 ≤ P i j) (hs : ∀ j, ∑ i, P i j = 1)
    (hr : ∀ j, Relation.ReflTransGen (fun j i => 0 < P i j) j o) :
    (fixedMatrix P o fun j => if j = o then 1 else 0).det ≠ 0 := by
  have hd := det_fixedMatrix_mass_ne_zero o hn hs hr
  obtain ⟨f, ⟨hf, hm⟩, hu⟩ := existsUnique_fixed_mass P o hs hd
  have hnn := fixed_nonneg hn hs hf hm hu
  have hpos : 0 < f o := by
    have propagate {i j : I} (hij : 0 < P i j) (hj : 0 < f j) : 0 < f i := by
      rw [← congrFun hf i, Matrix.mulVec_apply_eq_sum]
      exact (mul_pos hij hj).trans_le
        (Finset.single_le_sum (fun j _ => mul_nonneg (hn i j) (hnn j)) (Finset.mem_univ j))
    have hp : ∃ j, 0 < f j := by
      by_contra! h
      have hz (i : I) : f i = 0 := le_antisymm (h i) (hnn i)
      simp [hz] at hm
    obtain ⟨j, hj⟩ := hp
    have path (i : I) (h : Relation.ReflTransGen (fun j i => 0 < P i j) j i) : 0 < f i := by
      induction h with
      | refl => exact hj
      | tail _ hstep ih => exact propagate hstep ih
    exact path o (hr j)
  let M := fixedMatrix P o (fun j => if j = o then 1 else 0)
  have hker (g : I → K) (hg : M *ᵥ g = 0) : g = 0 := by
    have ho : g o = 0 := by
      simpa [M, fixedMatrix_mulVec, ite_mul] using congrFun hg o
    have hg' : P *ᵥ g = g := by
      have he (i : I) (hi : i ≠ o) : g i - (P *ᵥ g) i = 0 := by
        simpa [M, fixedMatrix_mulVec, hi] using congrFun hg i
      have hz : ∑ i, (g i - (P *ᵥ g) i) = 0 := by
        rw [Finset.sum_sub_distrib, sum_mulVec_of_colSum P hs, sub_self]
      rw [Finset.sum_eq_single o (fun i _ => he i) (fun h => (h (Finset.mem_univ o)).elim)] at hz
      exact funext fun i => (sub_eq_zero.mp (if hi : i = o then hi ▸ hz else he i hi)).symm
    let c := ∑ i, g i
    let v := g + (1 - c) • f
    have hv : P *ᵥ v = v := by
      dsimp only [v]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hf, hg']
    have hv' : ∑ i, v i = 1 := by
      simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hm, mul_one]
      exact add_sub_cancel c 1
    have he := congrFun (hu v ⟨hv, hv'⟩) o
    have hc : c = 0 := by
      simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ho, zero_add, sub_mul,
        one_mul, sub_eq_self] at he
      exact (mul_eq_zero.mp he).resolve_right hpos.ne'
    have he' := hu v ⟨hv, hv'⟩
    rwa [show v = g + f by simp [v, hc], add_eq_right] at he'
  have hi : Function.Injective M.mulVec := by
    intro f g he
    apply sub_eq_zero.mp
    apply hker
    rw [Matrix.mulVec_sub, he, sub_self]
  have hd' : IsUnit M.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    exact hi
  exact hd'.ne_zero

end Ordered

end TasepSchubert.Exchange
