/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Splice
public import TasepSchubert.Defs.Residue
public import TasepSchubert.Definitions
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Single
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Iteration of move residues

Applying the last residue first reproduces the product of all monomial weights.
-/

public section

namespace TasepSchubert.SpectralProof

open scoped BigOperators

/-- Applying a ring homomorphism to a residue weight amounts to mapping its roots. -/
private theorem residuePower_map {A B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (b : ℕ) (roots : Fin (b + 1) → A) (j : ℕ) :
    residuePower b (f ∘ roots) j = f (residuePower b roots j) := by
  by_cases h : b ≤ j
  · rw [residuePower_of_le _ h, residuePower_of_le _ h,
      ← MvPolynomial.map_hsymm (σ := Fin (b + 1)) (f := f), MvPolynomial.eval_map,
      MvPolynomial.eval₂_comp]
  · simp [residuePower, h]

/-- Separate the final variable of a simultaneous residue. -/
@[tasep_schubert "lem_coeff_fubini"]
theorem residue_joinLast {m : ℕ} (a : Fin m → ℕ) (b : ℕ)
    (F : Polynomial (MovePolynomial m)) :
    residue a (residueUnivariate b (fun k => MvPolynomial.C (uVar (k.val + 1))) F) =
      residue (snoc a b) (joinLast F) := by
  induction F using Polynomial.induction_on' with
  | add F G hF hG => simp only [map_add, hF, hG]
  | monomial j p =>
    induction p using MvPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial e c =>
      let weight (w d : ℕ) := residuePower w (fun k => uVar (k.val + 1)) d
      have hscalar : residuePower b (fun k => MvPolynomial.C (uVar (k.val + 1))) j =
          MvPolynomial.C (weight b j) :=
        residuePower_map (MvPolynomial.C : WeightPoly →+* MovePolynomial m)
          b (fun k => uVar (k.val + 1)) j
      let e' := e.mapDomain Fin.castSucc + Finsupp.single (Fin.last m) j
      have hjoin : joinLast (Polynomial.monomial j (MvPolynomial.monomial e c)) =
          MvPolynomial.monomial e' c := by
        change Polynomial.eval₂ _ _ (Polynomial.monomial j (MvPolynomial.monomial e c)) = _
        rw [Polynomial.eval₂_monomial]
        change MvPolynomial.rename Fin.castSucc (MvPolynomial.monomial e c) *
          MvPolynomial.X (Fin.last m) ^ j = _
        rw [MvPolynomial.rename_monomial, ← MvPolynomial.monomial_add_single]
      have hold (i : Fin m) : e' i.castSucc = e i := by
        simp [e', Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective m),
          Finsupp.single_eq_of_ne (Fin.castSucc_ne_last i)]
      have hlast : e' (Fin.last m) = j := by
        have h : Fin.last m ∉ Set.range Fin.castSucc := by
          rintro ⟨i, hi⟩
          exact Fin.castSucc_ne_last i hi
        simp [e', Finsupp.mapDomain_of_notMem_range e _ h]
      rw [residueUnivariate_monomial, hscalar, mul_comm (MvPolynomial.monomial e c),
        MvPolynomial.C_mul_monomial, hjoin, residue_monomial, residue_monomial]
      change (weight b j * c) * (∏ i, weight (a i) (e i)) =
        c * ∏ i, weight (snoc a b i) (e' i)
      rw [Fin.prod_univ_castSucc]
      simp only [snoc, Fin.snoc_castSucc, Fin.snoc_last, hold, hlast]
      ac_rfl

end TasepSchubert.SpectralProof
