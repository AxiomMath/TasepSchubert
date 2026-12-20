/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.MvPolynomial.Basic
import TasepSchubert.Proof.Tower.Residue
import TasepSchubert.Proof.Tower.StepMoment

/-!
# Descending iteration of the tower moments

Keep the final set of move indices while truncating the tower. The numerator through stage
`k` only involves indices strictly below `k`. Thus when the next difference column is expanded,
its exponent at the new index is the only contribution there besides the input monomial.
-/

public noncomputable section

namespace TasepSchubert.Tower

open MvPolynomial

variable {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid)

/-- The column of differences introduced by the line choice at `j`. -/
def differenceColumn (j : Fin m) : MvPolynomial (Fin m) ℤ :=
  ∏ i ∈ A.I j, (X j - X i)

/-- The product of the first `k` difference columns, in the full alphabet of move variables. -/
def prefixDifferences (k : ℕ) : MvPolynomial (Fin m) ℤ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), differenceColumn A i

private theorem prefix_succ (j : Fin m) :
    Finset.univ.filter (fun i : Fin m => i.val < j.val + 1) =
      insert j (Finset.univ.filter (fun i : Fin m => i.val < j.val)) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

private theorem prefixDifferences_succ (j : Fin m) :
    prefixDifferences A (j.val + 1) = differenceColumn A j * prefixDifferences A j.val := by
  rw [prefixDifferences, prefix_succ, Finset.prod_insert (by simp)]
  rfl

private theorem exponent_eq_zero_of_prefix {k : ℕ} (j : Fin m) (hj : k ≤ j.val)
    (v : Fin m →₀ ℕ) (hv : v ∈ (prefixDifferences A k).support) : v j = 0 := by
  have h : prefixDifferences A k ∈ supported ℤ {i : Fin m | i.val < k} := by
    apply Subalgebra.prod_mem
    intro i hi
    have hi' := (Finset.mem_filter.mp hi).2
    apply Subalgebra.prod_mem
    intro t ht
    apply Subalgebra.sub_mem
    · exact X_mem_supported.mpr hi'
    · have ht' : t.val < i.val := (Finset.mem_filter.mp ht).2.1
      exact X_mem_supported.mpr (ht'.trans hi')
  by_contra he
  have hmem := support_subset_vars_of_mem_support hv (Finsupp.mem_support_iff.mpr he)
  exact (not_lt_of_ge hj) (mem_supported.mp h hmem)

/-- The root polynomial with which the `j`th residue replaces an isolated power. -/
@[expose] def rootMoment (j : Fin m) (d : ℕ) : MvPolynomial (Fin (n - 1)) ℤ :=
  residuePower (A.b j)
    (fun k => X ⟨k.val, k.isLt.trans_le (Nat.succ_le_of_lt (hA.2 j))⟩) d

/-- Base change of the universal root moment to any commuting coefficient ring. -/
theorem map_rootMoment {R : Type*} [CommRing R] (φ : MvPolynomial (Fin (n - 1)) ℤ →+* R)
    (j : Fin m) (d : ℕ) : φ (rootMoment A hA j d) = residuePower (A.b j)
      (fun k => φ (X ⟨k.val, k.isLt.trans_le (Nat.succ_le_of_lt (hA.2 j))⟩)) d :=
  map_residuePower φ _ _ _

private def testMoments (k : ℕ) (a : Fin m →₀ ℕ) :
    MvPolynomial (Fin m) ℤ →ₗ[ℤ] MvPolynomial (Fin (n - 1)) ℤ :=
  (basisMonomials (Fin m) ℤ).constr ℤ fun v =>
    ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), rootMoment A hA i (a i + v i)

private theorem testMoments_monomial (k : ℕ) (a v : Fin m →₀ ℕ) (c : ℤ) :
    testMoments A hA k a (monomial v c) = C c *
      ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), rootMoment A hA i (a i + v i) := by
  rw [show monomial v c = c • monomial v (1 : ℤ) by simp [smul_monomial], map_smul]
  rw [← smul_eq_C_mul]
  congr 1
  exact (basisMonomials (Fin m) ℤ).constr_basis ℤ _ v

/-- The residue of a monomial against the first `k` columns of `D`, in the base roots. -/
def prefixMoment (k : ℕ) (a : Fin m →₀ ℕ) : MvPolynomial (Fin (n - 1)) ℤ :=
  testMoments A hA k a (prefixDifferences A k)

/-- At the base there is nothing to integrate. The unprocessed exponents are ignored. -/
theorem prefixMoment_zero (a : Fin m →₀ ℕ) : prefixMoment A hA 0 a = 1 := by
  simp only [prefixMoment, prefixDifferences, Nat.not_lt_zero, Finset.filter_false,
    Finset.prod_empty]
  change testMoments A hA 0 a (monomial 0 1) = 1
  rw [testMoments_monomial]
  simp

/-- At the final stage the prefix moment is exactly the coefficient polynomial of Lemma 4.2. -/
theorem prefixMoment_all (a : Fin m →₀ ℕ) :
    prefixMoment A hA m a = Chow.towerResidue A hA a := by
  have hD : MvPolynomial.map constantCoeff (D A.b) = prefixDifferences A m := by
    simp [D, prefixDifferences, differenceColumn, Fin.is_lt, ExtractionData.I]
  rw [prefixMoment, Chow.towerResidue, hD]
  conv_lhs => arg 2; rw [as_sum (prefixDifferences A m)]
  simp only [map_sum, testMoments_monomial, Fin.is_lt, Finset.filter_true, rootMoment]

/-- Integrate the last column first. Each of its monomials contributes its last-variable
moment and leaves its earlier powers for the remaining stages. -/
theorem prefixMoment_succ (j : Fin m) (a : Fin m →₀ ℕ) :
    prefixMoment A hA (j.val + 1) a = ∑ v ∈ (differenceColumn A j).support,
      C ((differenceColumn A j).coeff v) * rootMoment A hA j (a j + v j) *
        prefixMoment A hA j.val (a + v) := by
  unfold prefixMoment
  rw [prefixDifferences_succ]
  conv_lhs => arg 2; lhs; rw [as_sum (differenceColumn A j)]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  conv_lhs => arg 2; rhs; rw [as_sum (prefixDifferences A j.val)]
  conv_rhs => rhs; arg 2; rw [as_sum (prefixDifferences A j.val)]
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [monomial_mul_monomial, testMoments_monomial, testMoments_monomial, prefix_succ,
    Finset.prod_insert (by simp)]
  simp only [Finsupp.add_apply, exponent_eq_zero_of_prefix A j le_rfl w hw, add_zero,
    map_mul, add_assoc]
  ring

/-- The one-column residue expanded in precisely the monomials used by `prefixMoment_succ`.
Only the earlier roots are evaluated; the exponent at `j` remains in the residue variable. -/
theorem residue_differenceColumn {R : Type*} [CommRing R] (j : Fin m) (a : ℕ)
    (z : Fin m → R) (u : Fin (A.b j + 1) → R) :
    residueUnivariate (A.b j) u
      (Polynomial.X ^ a * ∏ i ∈ A.I j, (Polynomial.X - Polynomial.C (z i))) =
    ∑ v ∈ (differenceColumn A j).support, ((differenceColumn A j).coeff v : R) *
      (∏ i ∈ Finset.univ.filter (· < j), z i ^ v i) * residuePower (A.b j) u (a + v j) := by
  classical
  let φ := eval₂Hom (Polynomial.C.comp (Int.castRingHom R)) fun i : Fin m =>
    Polynomial.C (if i < j then z i else 1) * (if i = j then Polynomial.X else 1)
  have hcol : φ (differenceColumn A j) =
      ∏ i ∈ A.I j, (Polynomial.X - Polynomial.C (z i)) := by
    rw [differenceColumn, map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i < j := (Finset.mem_filter.mp hi).2.1
    simp [φ, hij, hij.ne]
  conv_lhs => rw [← hcol, as_sum (differenceColumn A j), map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  let b := (differenceColumn A j).coeff v
  let t := ∏ i ∈ Finset.univ.filter (· < j), z i ^ v i
  have hφ : φ (monomial v b) = Polynomial.C ((b : R) * t) * Polynomial.X ^ v j := by
    change eval₂Hom _ _ _ = _
    rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp only [mul_pow, ite_pow, one_pow, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, ← mul_assoc]
    congr 1
    rw [map_mul]
    congr 1
    simp [t, Finset.prod_filter, apply_ite, ← map_pow]
  change residueUnivariate _ _ (Polynomial.X ^ a * φ (monomial v b)) = _
  rw [hφ, mul_left_comm, ← pow_add, Polynomial.C_mul_X_pow_eq_monomial,
    residueUnivariate_monomial]

end TasepSchubert.Tower
