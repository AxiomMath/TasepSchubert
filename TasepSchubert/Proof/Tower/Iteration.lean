/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
public import TasepSchubert.Defs.Residue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Iterating column moments in universal base roots

At the last projection, expand in the last flag variable over the polynomial ring in earlier
variables. Applying its moment and then the earlier moments agrees with multiplying the
monomial weights in all variables. This works over the universal base-root polynomial ring,
without specializing either alphabet.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open MvPolynomial

variable {R : Type*} [CommSemiring R]

/-- The product of independent one-variable moments, extended linearly over base coefficients. -/
def productMoments {m : ℕ} (w : Fin m → ℕ → R) : MvPolynomial (Fin m) R →ₗ[R] R :=
  (basisMonomials (Fin m) R).constr R fun e => ∏ j, w j (e j)

/-- On a move monomial the independent moment factors over the move variables. -/
@[simp] theorem productMoments_monomial {m : ℕ} (w : Fin m → ℕ → R)
    (e : Fin m →₀ ℕ) (c : R) :
    productMoments w (monomial e c) = c * ∏ j, w j (e j) := by
  have hc : c • monomial e (1 : R) = monomial e c := by rw [smul_monomial, smul_eq_mul, mul_one]
  rw [← hc, map_smul, smul_eq_mul]
  congr 1
  simpa only [productMoments, coe_basisMonomials] using
    (basisMonomials (Fin m) R).constr_basis R (fun e => ∏ j, w j (e j)) e

/-- The univariate last flag variable joined to the prefix variables. -/
def adjoinLast {m : ℕ} : Polynomial (MvPolynomial (Fin m) R) →+* MvPolynomial (Fin (m + 1)) R :=
  Polynomial.eval₂RingHom (rename Fin.castSucc).toRingHom (X (Fin.last m))

/-- Integrating the last variable first agrees with the product functional on all variables. -/
theorem productMoments_adjoinLast {m : ℕ} (w : Fin (m + 1) → ℕ → R)
    (p : Polynomial (MvPolynomial (Fin m) R)) :
    productMoments w (adjoinLast p) =
      productMoments (fun i => w i.castSucc)
        (((Polynomial.basisMonomials (MvPolynomial (Fin m) R)).constr (MvPolynomial (Fin m) R)
          (fun a => C (w (Fin.last m) a))) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial j p =>
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial e c =>
      let e' := e.mapDomain Fin.castSucc + Finsupp.single (Fin.last m) j
      have hj : adjoinLast (Polynomial.monomial j (monomial e c)) = monomial e' c := by
        change Polynomial.eval₂ _ _ _ = _
        rw [Polynomial.eval₂_monomial]
        change rename Fin.castSucc (monomial e c) * X (Fin.last m) ^ j = _
        rw [rename_monomial, ← monomial_add_single]
      have he (i : Fin m) : e' i.castSucc = e i := by
        simp [e', Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m),
          Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]
      have hel : e' (Fin.last m) = j := by
        have h : Fin.last m ∉ Set.range Fin.castSucc :=
          fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi
        simp [e', Finsupp.mapDomain_of_notMem_range e _ h]
      have hmon : Polynomial.monomial j (monomial e c) =
          (monomial e c) • Polynomial.monomial j (1 : MvPolynomial (Fin m) R) := by
        rw [Polynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hj, hmon, map_smul, productMoments_monomial]
      have hb := (Polynomial.basisMonomials (MvPolynomial (Fin m) R)).constr_basis
        (MvPolynomial (Fin m) R) (fun a => (C (w (Fin.last m) a) : MvPolynomial (Fin m) R)) j
      rw [show Polynomial.monomial j (1 : MvPolynomial (Fin m) R) =
        Polynomial.basisMonomials _ j by simp, hb, smul_eq_mul, mul_comm (monomial e c),
        C_mul_monomial, productMoments_monomial, Fin.prod_univ_castSucc, hel]
      simp only [he]
      ac_rfl

/-- Applying the column functionals to `D` times a monomial gives the exact universal
moment polynomial of the tower formula of Lemma 4.2. -/
theorem productMoments_D_monomial {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid)
    (e : Fin m →₀ ℕ) :
    let R := MvPolynomial (Fin (n - 1)) ℤ
    let w (j : Fin m) := residuePower (A.b j) (fun k =>
      (X ⟨k.val, k.isLt.trans_le (Nat.succ_le_of_lt (hA.2 j))⟩ : R))
    productMoments w (MvPolynomial.map (C : ℤ →+* R) (MvPolynomial.map constantCoeff (D A.b)) *
      monomial e 1) = Chow.towerResidue A hA e := by
  classical
  intro R w
  let P := MvPolynomial.map constantCoeff (D A.b)
  change productMoments w (MvPolynomial.map C P * monomial e 1) = ∑ v ∈ P.support, _
  conv_lhs => rw [as_sum P, map_sum, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [map_monomial, monomial_mul_monomial, mul_one, productMoments_monomial,
    Finsupp.add_apply]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  rw [add_comm]

/-- The integer difference product of the paper, read over any coefficient ring. -/
abbrev differencePolynomial {m : ℕ} (b : Fin m → ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin m) R :=
  MvPolynomial.map (Int.castRingHom R) (MvPolynomial.map constantCoeff (D b))

/-- Earlier moves contributing a difference at the last stage, indexed within the prefix. -/
def lastIncoming {m : ℕ} (b : Fin (m + 1) → ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => m ≤ i.val + b i.castSucc

/-- The differences for the last flag line, as a polynomial in that line's variable. -/
def lastColumn {m : ℕ} (b : Fin (m + 1) → ℕ) (R : Type*) [CommRing R] :
    Polynomial (MvPolynomial (Fin m) R) :=
  ∏ i ∈ lastIncoming b, (Polynomial.X - Polynomial.C (X i))

private theorem differencePolynomial_eq {m : ℕ} (b : Fin m → ℕ) (R : Type*) [CommRing R] :
    differencePolynomial b R =
      ∏ j, ∏ i ∈ incomingMoves b j, ((X j - X i) : MvPolynomial _ R) := by
  simp [differencePolynomial, D, incomingMoves]

/-- The mapped product splits into the earlier difference product and the final column. -/
theorem differencePolynomial_last {m : ℕ} (b : Fin (m + 1) → ℕ) (R : Type*) [CommRing R] :
    differencePolynomial b R = adjoinLast
      (Polynomial.C (differencePolynomial (fun i => b i.castSucc) R) * lastColumn b R) := by
  have hold (j : Fin m) : incomingMoves b j.castSucc =
      (incomingMoves (fun i : Fin m => b i.castSucc) j).map Fin.castSuccEmb := by
    ext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [incomingMoves, ExtractionData.I, show ¬ Fin.last m < j.castSucc from fun h => by
        have := j.isLt; exact (Nat.not_lt_of_ge this.le) h]
    · simp [incomingMoves, ExtractionData.I]
  have hlast : incomingMoves b (Fin.last m) = (lastIncoming b).map Fin.castSuccEmb := by
    ext i
    refine Fin.lastCases (by simp [incomingMoves, ExtractionData.I]) (fun k => ?_) i
    simp [incomingMoves, ExtractionData.I, lastIncoming]
  have hC (p : MvPolynomial (Fin m) R) : adjoinLast (Polynomial.C p) = rename Fin.castSucc p :=
    Polynomial.eval₂_C ..
  have hX : adjoinLast (R := R) (Polynomial.X : Polynomial (MvPolynomial (Fin m) R)) =
      X (Fin.last m) := Polynomial.eval₂_X ..
  rw [differencePolynomial_eq, Fin.prod_univ_castSucc, map_mul, hC, differencePolynomial_eq]
  simp only [hold, hlast, Finset.prod_map, Fin.coe_castSuccEmb, lastColumn, map_prod, map_sub,
    hX, hC, rename_X]

/-- The last-column functional on polynomials over the prefix variables. -/
def lastMoment {m : ℕ} (w : ℕ → R) :
    Polynomial (MvPolynomial (Fin m) R) →ₗ[MvPolynomial (Fin m) R] MvPolynomial (Fin m) R :=
  (Polynomial.basisMonomials _).constr (MvPolynomial (Fin m) R) fun a => C (w a)

/-- Forgetting the last variable after inserting its incoming differences leaves exactly the
universal residue with the shorter schedule's difference product. -/
theorem productMoments_lastStep {R : Type*} [CommRing R] {m : ℕ} (b : Fin (m + 1) → ℕ)
    (w : Fin (m + 1) → ℕ → R) (p : Polynomial (MvPolynomial (Fin m) R)) :
    productMoments w (differencePolynomial b R * adjoinLast p) =
      productMoments (fun i => w i.castSucc) (differencePolynomial (fun i => b i.castSucc) R *
        lastMoment (w (Fin.last m)) (lastColumn b R * p)) := by
  rw [differencePolynomial_last, ← map_mul, mul_assoc, productMoments_adjoinLast,
    Polynomial.C_mul', map_smul, smul_eq_mul]
  rfl

end TasepSchubert.Tower
