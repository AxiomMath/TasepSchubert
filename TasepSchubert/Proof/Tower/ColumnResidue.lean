/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Tower.IteratedResidue
public import TasepSchubert.Proof.Tower.Iteration
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Comparing the last-column weight to the universal one-stage residue

The geometric formula indexes earlier roots in the full set of moves. The iteration indexes
them in the shorter prefix. The two incoming products agree via the increasing inclusion,
and the complete homogeneous weight maps from the base ring into the prefix polynomial ring.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open MvPolynomial

variable {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid)

/-- The available flag variables before step `j`, extended by zero at unbuilt steps. -/
def prefixVariable (R : Type*) [CommRing R] (j i : Fin m) : MvPolynomial (Fin j.val) R :=
  if h : i.val < j.val then X ⟨i.val, h⟩ else 0

/-- Encoding a variable by its prefix index and by its full index gives the same root. -/
theorem prefixVariable_castLE (R : Type*) [CommRing R] (j : Fin m) (i : Fin j.val) :
    prefixVariable R j (i.castLE j.isLt.le) = X i := dite_eq_left i.isLt

/-- The last column for the prefix agrees with the product indexed by the full incoming set. -/
theorem lastColumn_eq_incoming (R : Type*) [CommRing R] (j : Fin m) :
    lastColumn (fun i => A.b (i.castLE j.isLt)) R =
      ∏ i ∈ A.I j, (Polynomial.X - Polynomial.C (prefixVariable R j i)) := by
  apply Finset.prod_bij (fun i _ => i.castLE j.isLt.le)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, (Finset.mem_filter.mp hi).2⟩
  · intro i _ k _ hik
    exact Fin.ext (congrArg (fun l : Fin m => l.val) hik)
  · intro i hi
    obtain ⟨hij, h⟩ := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.val, hij⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Fin.ext rfl⟩
  · intro i _
    rw [prefixVariable_castLE]

/-- Taking a polynomial coefficient in the variables already built commutes with the
complete-homogeneous residue weight. -/
theorem lastMoment_rootMoment (j : Fin m) :
    lastMoment (m := j.val) (rootMoment A hA j) = residueUnivariate (A.b j)
      (fun k => C (X ⟨k.val, k.isLt.trans_le (Nat.succ_le_of_lt (hA.2 j))⟩)) := by
  unfold lastMoment residueUnivariate
  congr 1
  funext a
  unfold rootMoment
  by_cases ha : A.b j ≤ a
  · rw [residuePower_of_le _ ha, residuePower_of_le _ ha,
      ← MvPolynomial.map_hsymm (σ := Fin (A.b j + 1))
        (f := (C : MvPolynomial (Fin (n - 1)) ℤ →+* MvPolynomial (Fin j.val) _)),
      MvPolynomial.eval_map, MvPolynomial.eval₂_comp]
    rfl
  · simp [residuePower, ha]

/-- This is the stage moment in the exact root polynomial ring used for the final iteration. -/
theorem lastMoment_eq_columnResidue (j : Fin m) (a : ℕ) :
    lastMoment (rootMoment A hA j) (lastColumn (fun i => A.b (i.castLE j.isLt))
      (MvPolynomial (Fin (n - 1)) ℤ) * Polynomial.X ^ a) =
        residueUnivariate (A.b j)
          (fun k => C (X ⟨k.val, k.isLt.trans_le (Nat.succ_le_of_lt (hA.2 j))⟩))
          (Polynomial.X ^ a * ∏ i ∈ A.I j, (Polynomial.X - Polynomial.C
            (prefixVariable (MvPolynomial (Fin (n - 1)) ℤ) j i))) := by
  rw [lastMoment_rootMoment, lastColumn_eq_incoming, mul_comm]

/-- At full length, the product of the universal root moments is the polynomial tested in
Lemma 4.2, not just its specialization at the TASEP weights. -/
theorem full_productMoments (a : Fin m →₀ ℕ) :
    productMoments (rootMoment A hA) (differencePolynomial A.b _ * monomial a 1) =
      Chow.towerResidue A hA a := by
  have hC : Int.castRingHom (MvPolynomial (Fin (n - 1)) ℤ) = C := Subsingleton.elim _ _
  unfold differencePolynomial rootMoment
  rw [hC]
  exact productMoments_D_monomial A hA a

end TasepSchubert.Tower
