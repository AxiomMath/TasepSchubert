/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Tower.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Successive integration of Chow classes over a tower

Use the one-stage projective formula on powers of the last variable, and the projection
formula on earlier variables. This works before specializing the coefficient class on the
base; unlike a ring presentation for Chow cohomology it needs only additive homology groups.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open MvPolynomial

variable {R : Type*} [CommRing R]

/-- Every polynomial in a flag's variables is a polynomial in the last line over its prefix. -/
theorem adjoinLast_surjective {m : ℕ} : Function.Surjective (adjoinLast (m := m) (R := R)) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨Polynomial.C (C r), by simp [adjoinLast]⟩
  | add p q hp hq =>
    obtain ⟨p, rfl⟩ := hp
    obtain ⟨q, rfl⟩ := hq
    exact ⟨p + q, map_add ..⟩
  | mul_X p i hp =>
    obtain ⟨p, rfl⟩ := hp
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact ⟨p * Polynomial.X, by rw [map_mul]; simp [adjoinLast]⟩
    · exact ⟨p * Polynomial.C (X j), by rw [map_mul]; simp [adjoinLast]⟩

/-- A one-column geometric moment and the projection formula determine the entire stage map. -/
theorem push_last_polynomial {H H' : Type*} [AddCommGroup H] [AddCommGroup H'] {m : ℕ}
    (b : Fin (m + 1) → ℕ) (w : ℕ → R)
    (base : MvPolynomial (Fin m) R →+* AddMonoid.End H)
    (top : MvPolynomial (Fin (m + 1)) R →+* AddMonoid.End H')
    (push : H' →+ H) (pull : H →+ H')
    (proj : ∀ q y, push (top (rename Fin.castSucc q) y) = base q (push y))
    (mom : ∀ (a : ℕ) (x : H), push ((top (X (Fin.last m)) ^ a) (pull x)) =
      base (lastMoment w (lastColumn b R * Polynomial.X ^ a)) x)
    (p : Polynomial (MvPolynomial (Fin m) R)) (x : H) :
    push (top (adjoinLast p) (pull x)) = base (lastMoment w (lastColumn b R * p)) x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add]
    change push (top (adjoinLast p) (pull x) + top (adjoinLast q) (pull x)) =
      base (lastMoment w (lastColumn b R * p)) x + base (lastMoment w (lastColumn b R * q)) x
    rw [map_add, hp, hq]
  | monomial a c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    have hC : adjoinLast (Polynomial.C c) = rename Fin.castSucc c := Polynomial.eval₂_C ..
    have hX : adjoinLast (R := R) (Polynomial.X : Polynomial (MvPolynomial (Fin m) R)) =
      X (Fin.last m) := Polynomial.eval₂_X ..
    rw [hC, hX]
    change push (top (rename Fin.castSucc c) ((top (X (Fin.last m)) ^ a) (pull x))) = _
    rw [proj, mom, ← mul_assoc, mul_comm (lastColumn b R) (Polynomial.C c), mul_assoc,
      Polynomial.C_mul', map_smul, smul_eq_mul, map_mul base]
    rfl

/-- Iterate the polynomial push formula in the order last stage to first. The result on each
prefix is the simultaneous residue with exactly that prefix's difference product. -/
theorem iterate_projective_moments {m : ℕ} (b : Fin m → ℕ) (w : Fin m → ℕ → R)
    (H : Fin (m + 1) → Type*) [∀ k, AddCommGroup (H k)]
    (act : ∀ k, MvPolynomial (Fin k.val) R →+* AddMonoid.End (H k))
    (push : ∀ j : Fin m, H j.succ →+ H j.castSucc)
    (pull : ∀ j : Fin m, H j.castSucc →+ H j.succ)
    (down : ∀ k, H k →+ H 0) (up : ∀ k, H 0 →+ H k)
    (down₀ : ∀ x, down 0 x = x) (up₀ : ∀ x, up 0 x = x)
    (downS : ∀ j y, down j.succ y = down j.castSucc (push j y))
    (upS : ∀ j x, up j.succ x = pull j (up j.castSucc x))
    (proj : ∀ j q y, push j (act j.succ (rename Fin.castSucc q) y) = act j.castSucc q (push j y))
    (mom : ∀ (j : Fin m) (a : ℕ) (x : H j.castSucc),
      push j ((act j.succ (X (Fin.last j.val)) ^ a) (pull j x)) = act j.castSucc
        (lastMoment (w j) (lastColumn (fun i => b (i.castLE j.isLt)) R * Polynomial.X ^ a)) x)
    (k : Fin (m + 1)) (p : MvPolynomial (Fin k.val) R) (x : H 0) :
    down k (act k p (up k x)) = act 0 (C (productMoments
      (fun i => w (i.castLE (Nat.le_of_lt_succ k.isLt)))
      (differencePolynomial (fun i => b (i.castLE (Nat.le_of_lt_succ k.isLt))) R * p))) x := by
  induction k using Fin.induction with
  | zero =>
    rw [down₀, up₀]
    have hp : ∃ c : R, p = C c := by
      induction p using MvPolynomial.induction_on with
      | C c => exact ⟨c, rfl⟩
      | add p q hp hq =>
        obtain ⟨c, rfl⟩ := hp
        obtain ⟨d, rfl⟩ := hq
        exact ⟨_, (map_add _ _ _).symm⟩
      | mul_X _ i _ => exact Fin.elim0 i
    obtain ⟨c, rfl⟩ := hp
    have he (B : Fin 0 → ℕ) (W : Fin 0 → ℕ → R) :
        productMoments W (differencePolynomial B R * C c) = c := by
      simp only [differencePolynomial, D, Fin.prod_univ_zero, map_one, one_mul]
      change productMoments W (monomial 0 c) = c
      rw [productMoments_monomial, Fin.prod_univ_zero, mul_one]
    exact congrArg (fun v : R => act 0 (C v) x) (he _ _).symm
  | succ j ih =>
    obtain ⟨p, rfl⟩ := adjoinLast_surjective p
    let bj : Fin (j.val + 1) → ℕ := fun i => b (i.castLE j.isLt)
    let wj : Fin (j.val + 1) → ℕ → R := fun i => w (i.castLE j.isLt)
    rw [downS, upS, push_last_polynomial bj (w j) _ _ _ _ (proj j) (mom j), ih]
    exact congrArg (fun v : R => act 0 (C v) x) (productMoments_lastStep bj wj p).symm

end TasepSchubert.Tower
