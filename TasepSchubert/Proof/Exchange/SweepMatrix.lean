/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Exchange.Bond
public import TasepSchubert.Proof.Exchange.FixedVector
import Mathlib.Algebra.Group.End

/-!
# Matrices of sweeps with site parameters held fixed

A step moves part of each source entry along an equivalence of the states. This description
makes its column sums and its behavior under specialization independent of the formula for
the move probability.
-/

@[expose] public section

open scoped Matrix

namespace TasepSchubert.Exchange

variable {I K : Type*} [DecidableEq I]

/-- Move fraction `a w` of the source state `w` to `s w` and keep the remainder at `w`. -/
def jumpMatrix [Ring K] (s : Equiv.Perm I) (a : I → K) : Matrix I I K :=
  fun u w => (if u = w then 1 - a w else 0) + (if u = s w then a w else 0)

/-- The linearly updated entry is the retained weight plus the contribution of its predecessor. -/
theorem jumpMatrix_mulVec [Fintype I] [Ring K] (s : Equiv.Perm I) (a f : I → K) (u : I) :
    (jumpMatrix s a *ᵥ f) u = (1 - a u) * f u + a (s.symm u) * f (s.symm u) := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [jumpMatrix, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, add_right_inj]
  have he (i : I) : u = s i ↔ s.symm u = i := s.symm_apply_eq.symm
  simp [he]

/-- The two entries contributed by each source state sum to one. -/
theorem jumpMatrix_colSum [Fintype I] [Ring K] (s : Equiv.Perm I) (a : I → K) (w : I) :
    ∑ u, jumpMatrix s a u w = 1 := by
  simp [jumpMatrix, Finset.sum_add_distrib]

/-- Ring homomorphisms transport a jump matrix using just the jump fractions. -/
theorem map_jumpMatrix {R A : Type*} [Fintype I] [CommRing R] [CommRing A] (S : R →+* A)
    (s : Equiv.Perm I) (a : I → R) :
    S.mapMatrix (jumpMatrix s a) = jumpMatrix s (S ∘ a) := by
  ext i j : 1
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jumpMatrix, map_add, apply_ite S, map_sub,
    map_one, map_zero, Function.comp_apply]

omit [DecidableEq I] in
/-- Products of matrices with unit column sums have unit column sums. -/
theorem mul_colSum [Fintype I] [CommRing K] (M N : Matrix I I K)
    (hM : ∀ j, ∑ i, M i j = 1) (hN : ∀ j, ∑ i, N i j = 1) (j : I) :
    ∑ i, (M * N) i j = 1 := by
  simp only [Matrix.mul_apply]
  rw [Finset.sum_comm]
  simpa only [← Finset.sum_mul, hM, one_mul] using hN j

omit [DecidableEq I] in
/-- A product of two nonnegative matrices is nonnegative. -/
theorem mul_entry_nonneg [Fintype I] [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {M N : Matrix I I K} (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j) (i j : I) :
    0 ≤ (M * N) i j := by
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hM i k) (hN k j)

omit [DecidableEq I] in
/-- Any positive two-step path witnesses a positive entry in the product of two
nonnegative matrices. -/
theorem mul_entry_pos [Fintype I] [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {M N : Matrix I I K} (hM : ∀ i j, 0 ≤ M i j) (hN : ∀ i j, 0 ≤ N i j)
    {i j k : I} (h₁ : 0 < M i k) (h₂ : 0 < N k j) : 0 < (M * N) i j := by
  exact (mul_pos h₁ h₂).trans_le
    (Finset.single_le_sum (fun z _ => mul_nonneg (hM i z) (hN z j)) (Finset.mem_univ k))

/-- A jump matrix is nonnegative if its jump fractions lie in `[0,1]`. -/
theorem jumpMatrix_nonneg [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Equiv.Perm I) (a : I → K) (ha : ∀ w, 0 ≤ a w ∧ a w ≤ 1) (i j : I) :
    0 ≤ jumpMatrix s a i j := by
  apply add_nonneg
  · split <;> first | exact sub_nonneg.mpr (ha j).2 | exact le_rfl
  · split <;> first | exact (ha j).1 | exact le_rfl

/-- Both skipping a jump of weight less than one and taking a jump of positive weight
contribute positive entries. -/
theorem jumpMatrix_pos [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Equiv.Perm I) (a : I → K) (ha : ∀ w, 0 ≤ a w ∧ a w < 1) (w : I) :
    0 < jumpMatrix s a w w ∧ (0 < a w → 0 < jumpMatrix s a (s w) w) := by
  constructor
  · change 0 < (if w = w then 1 - a w else 0) + _
    rw [ite_eq_left rfl]
    exact add_pos_of_pos_of_nonneg (sub_pos.mpr (ha w).2) (by
      split <;> first | exact (ha w).1 | exact le_rfl)
  · intro h
    change 0 < _ + (if s w = s w then a w else 0)
    rw [ite_eq_left rfl]
    exact add_pos_of_nonneg_of_pos (by split <;> first | exact sub_nonneg.mpr (ha w).2.le |
      exact le_rfl) h

/-- The swap of two sites, as an involution of the state space. -/
def swapEquiv (i j : I) : Equiv.Perm (Equiv.Perm I) := Equiv.mulRight (Equiv.swap i j)

/-- A swap acts on states by precomposition on their sites. -/
theorem swapEquiv_apply (i j : I) (w : Equiv.Perm I) : swapEquiv i j w = swapWord i j w := rfl

/-- The inverse of this state transformation is the same swap. -/
theorem swapEquiv_symm_apply (i j : I) (w : Equiv.Perm I) :
    (swapEquiv i j).symm w = swapWord i j w := by
  apply (swapEquiv i j).injective
  rw [Equiv.apply_symm_apply, swapEquiv_apply, swapWord_swapWord]

variable [LinearOrder I] [Field K]

/-- The jump fraction on a step of the local scattering matrix. -/
def jumpWeight (x v : I → K) (a b : K) (i j : I) (w : Equiv.Perm I) : K :=
  if w i < w j then 1 - keepWeight (x (w i)) (v (w j)) a b else 0

variable [Fintype I]

/-- The jump matrix of the scattering step realizes the local update. -/
theorem bondUpdate_eq_mulVec (x v : I → K) (a b : K) (i j : I)
    (f : Equiv.Perm I → K) :
    bondUpdate x v a b i j f = (jumpMatrix (swapEquiv i j) (jumpWeight x v a b i j)) *ᵥ f := by
  funext w
  rw [jumpMatrix_mulVec, swapEquiv_symm_apply]
  simp only [bondUpdate, jumpWeight, swapWord_left, swapWord_right]
  rcases lt_trichotomy (w i) (w j) with h | h | h
  · simp [h, h.not_gt]
  · simp [h]
  · simp [h, h.not_gt]

/-- A local update preserves the sum of all entries. -/
theorem sum_bondUpdate (x v : I → K) (a b : K) (i j : I) (f : Equiv.Perm I → K) :
    ∑ w, bondUpdate x v a b i j f w = ∑ w, f w := by
  rw [bondUpdate_eq_mulVec]
  exact sum_mulVec_of_colSum _ (jumpMatrix_colSum _ _) _

section MatrixSweep

variable {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]

/-- A product of constitutive jump matrices, with step zero acting first. -/
def sweepMatrix (s : ℕ → Equiv.Perm J) (a : ℕ → J → R) : ℕ → Matrix J J R
  | 0 => 1
  | k + 1 => jumpMatrix (s k) (a k) * sweepMatrix s a k

/-- A sweep has column sums one. -/
theorem sweepMatrix_colSum (s : ℕ → Equiv.Perm J) (a : ℕ → J → R) (k : ℕ) (w : J) :
    ∑ i, sweepMatrix s a k i w = 1 := by
  induction k generalizing w with
  | zero => simp [sweepMatrix, Matrix.one_apply]
  | succ k ih => exact mul_colSum _ _ (jumpMatrix_colSum _ _) ih w

/-- Specialize all the jump fractions in a sweep. -/
theorem map_sweepMatrix {A : Type*} [CommRing A] (S : R →+* A) (s : ℕ → Equiv.Perm J)
    (a : ℕ → J → R) (k : ℕ) :
    S.mapMatrix (sweepMatrix s a k) = sweepMatrix s (fun k => S ∘ a k) k := by
  induction k with
  | zero => exact map_one S.mapMatrix
  | succ k ih => rw [sweepMatrix, sweepMatrix, map_mul, map_jumpMatrix, ih]

/-- A step of weight one simply reindexes the rows of a matrix. -/
theorem jumpMatrix_one_mul (s : Equiv.Perm J) (M : Matrix J J R) (i j : J) :
    ((jumpMatrix s 1 : Matrix J J R) * M) i j = M (s.symm i) j := by
  let f := fun i => M i j
  change (jumpMatrix s 1 *ᵥ f) i = f (s.symm i)
  simp [jumpMatrix_mulVec]

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- A sweep of nonnegative steps is nonnegative. -/
theorem sweepMatrix_nonneg (s : ℕ → Equiv.Perm J) (a : ℕ → J → R) (k : ℕ)
    (ha : ∀ l < k, ∀ w, 0 ≤ a l w ∧ a l w ≤ 1) (i j : J) :
    0 ≤ sweepMatrix s a k i j := by
  induction k generalizing i j with
  | zero => simp only [sweepMatrix, Matrix.one_apply]; split <;> simp
  | succ k ih =>
    exact mul_entry_nonneg (jumpMatrix_nonneg _ _ (ha k (by omega)))
      (ih fun l hl => ha l (by omega)) i j

/-- A sweep can keep every state in place, or take any one positive step and skip all the
other steps, provided every skip has positive probability. -/
theorem sweepMatrix_pos (s : ℕ → Equiv.Perm J) (a : ℕ → J → R) (k : ℕ)
    (ha : ∀ l < k, ∀ w, 0 ≤ a l w ∧ a l w < 1) (w : J) :
    0 < sweepMatrix s a k w w ∧
      ∀ l < k, 0 < a l w → 0 < sweepMatrix s a k (s l w) w := by
  induction k generalizing w with
  | zero => simp [sweepMatrix, Matrix.one_apply]
  | succ k ih =>
    have h₀ : ∀ l < k, ∀ w, 0 ≤ a l w ∧ a l w < 1 := fun l hl => ha l (by omega)
    have hn₁ := jumpMatrix_nonneg (s k) (a k) fun w =>
      ⟨(ha k (by omega) w).1, (ha k (by omega) w).2.le⟩
    have hn₂ := sweepMatrix_nonneg s a k fun l hl w => ⟨(h₀ l hl w).1, (h₀ l hl w).2.le⟩
    have hs := jumpMatrix_pos (s k) (a k) (ha k (by omega))
    refine ⟨mul_entry_pos hn₁ hn₂ (hs w).1 (ih h₀ w).1, fun l hl hp => ?_⟩
    by_cases he : l = k
    · subst l
      exact mul_entry_pos hn₁ hn₂ ((hs w).2 hp) (ih h₀ w).1
    · exact mul_entry_pos hn₁ hn₂ (hs (s l w)).1 ((ih h₀ w).2 l (by omega) hp)

end MatrixSweep

end TasepSchubert.Exchange
