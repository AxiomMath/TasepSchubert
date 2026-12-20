/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.AffineGeometry
public import TasepSchubert.Defs.FlagInputs
public import TasepSchubert.Proof.Chow.CommutingEvaluation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.BigOperators
import TasepSchubert.Bridge.FirstChernOperator
import TasepSchubert.Bridge.ProjectiveLines
import TasepSchubert.Proof.Connections.SchubertSums
import TasepSchubert.Proof.Tower.GeometricMoment

/-!
# Lifting evaluation in the finite flag alphabets

The ordered-monomial convention of the flag positivity input agrees with evaluation in
the commuting root operators. Restricting those operators to the two displayed prefixes
identifies the tower polynomial with the tautological class used in the input.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry AffineGeometry Bridge Chow FlagInputs MvPolynomial
open Stacks.Chow (fieldChowSituation)

/-- The full joint family of flag roots, with `false` indexing rows and `true` columns. -/
def flagRootFamily {N : ℕ} {R : Type*} (c : Bool → Fin N → R) : Fin N ⊕ Fin N → R :=
  Sum.elim (c false) (c true)

/-- Inclusion of the two displayed prefixes into the two complete flag alphabets. -/
def flagPrefixIndex {n N : ℕ} (hr : n - 1 ≤ N) : MatrixBasis n → Fin N ⊕ Fin N :=
  Sum.map (Fin.castLE hr) (Fin.castLE hr)

/-- The roots of the two displayed prefixes of the two flags. -/
def flagPrefixRoots {n N : ℕ} {R : Type*} (hr : n - 1 ≤ N) (c : Bool → Fin N → R) :
    MatrixBasis n → R := flagRootFamily c ∘ flagPrefixIndex hr

/-- Restricting the joint family to the prefixes preserves commutation across both flags. -/
theorem flagPrefixRoots_commute {n N : ℕ} {R : Type*} [Monoid R] (hr : n - 1 ≤ N)
    (c : Bool → Fin N → R) (hc : ∀ i j, Commute (flagRootFamily c i) (flagRootFamily c j)) :
    ∀ i j, Commute (flagPrefixRoots hr c i) (flagPrefixRoots hr c j) :=
  fun i j => hc (flagPrefixIndex hr i) (flagPrefixIndex hr j)

/-- A row root in the prefix is the corresponding first-flag root. -/
@[simp] theorem flagPrefixRoots_inl {n N : ℕ} {R : Type*} (hr : n - 1 ≤ N)
    (c : Bool → Fin N → R) (p : Fin (n - 1)) :
    flagPrefixRoots hr c (Sum.inl p) = c false (p.castLE hr) := rfl

/-- A column root in the prefix is the corresponding second-flag root. -/
@[simp] theorem flagPrefixRoots_inr {n N : ℕ} {R : Type*} (hr : n - 1 ≤ N)
    (c : Bool → Fin N → R) (k : Fin (n - 1)) :
    flagPrefixRoots hr c (Sum.inr k) = c true (k.castLE hr) := rfl

/-- The finite root family can also be written directly as a sum eliminator. -/
theorem flagPrefixRoots_eq_sumElim {n N : ℕ} {R : Type*} (hr : n - 1 ≤ N)
    (c : Bool → Fin N → R) : flagPrefixRoots hr c =
      Sum.elim (fun p => c false (p.castLE hr)) (fun k => c true (k.castLE hr)) := by
  funext i
  cases i <;> rfl

/-- The complete-flag root operators commute, also between the two different flags. -/
theorem flagRootFamily_commute_of_tautological {N : ℕ} (F : Model Bool N)
    (c : Bool → Fin N → AddMonoid.End (Chow.Group F.X)) (ht : IsTautologicalAction F c) :
    ∀ i j, Commute (flagRootFamily c i) (flagRootFamily c j) := by
  let := F.smooth
  obtain ⟨L, _, hL⟩ := ht
  have h (a b : Bool) (i j : Fin N) : Commute (c a i) (c b j) := by
    let := invertible_of_hasRank (hL a i).1
    let := invertible_of_hasRank (hL b j).1
    let := (hasRank_iff _ 1).mp (hL a i).1
    let := (hasRank_iff _ 1).mp (hL b j).1
    have hi := eq_firstChernTotal ℂ F.s (L a i) (hL a i)
    have hj := eq_firstChernTotal ℂ F.s (L b j) (hL b j)
    rw [← neg_neg (c a i), hi, ← neg_neg (c b j), hj]
    exact Tower.lineRoots_commute ℂ F.s (L a i) (L b j)
  rintro (i | i) (j | j) <;> exact h _ _ i j

private def literalIndex (N : ℕ) : (Fin N ⊕ Fin N) ↪ (ℕ ⊕ ℕ) where
  toFun := Sum.map (fun i => i.val + 1) (fun i => i.val + 1)
  inj' := by
    rintro (i | i) (j | j) h <;> simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
      Sum.inr.injEq, Sum.inl_ne_inr, Sum.inr_ne_inl, Nat.add_right_cancel_iff] at h ⊢ <;>
      exact Fin.ext h

/-- Read the one-based variables in the finite rank-`N` alphabets. The ordered evaluation
omits the powers outside these alphabets, so their variables are sent to `1`. -/
def flagFiniteCoordinates (N : ℕ) : WeightPoly →+* MvPolynomial (Fin N ⊕ Fin N) ℤ :=
  let coord (tag : Fin N → Fin N ⊕ Fin N) (p : ℕ) :=
    if hp : 0 < p ∧ p ≤ N then
      (X (tag ⟨p - 1, by omega⟩) : MvPolynomial (Fin N ⊕ Fin N) ℤ)
    else 1
  eval₂Hom C (Sum.elim (coord Sum.inl) (coord Sum.inr))

private theorem flagFiniteCoordinates_X_literal (N : ℕ) (i : Fin N ⊕ Fin N) :
    flagFiniteCoordinates N (X (literalIndex N i)) = X i := by
  cases i with
  | inl j =>
    have h : 0 < j.val + 1 ∧ j.val + 1 ≤ N := ⟨Nat.succ_pos _, j.isLt⟩
    change flagFiniteCoordinates N (X (Sum.inl (j.val + 1))) = _
    simp [flagFiniteCoordinates, h]
  | inr j =>
    have h : 0 < j.val + 1 ∧ j.val + 1 ≤ N := ⟨Nat.succ_pos _, j.isLt⟩
    change flagFiniteCoordinates N (X (Sum.inr (j.val + 1))) = _
    simp [flagFiniteCoordinates, h]

private theorem flagFiniteCoordinates_X_of_notMem (N : ℕ) (i : ℕ ⊕ ℕ)
    (hi : i ∉ Finset.univ.map (literalIndex N)) : flagFiniteCoordinates N (X i) = 1 := by
  cases i with
  | inl p =>
    have hp : ¬ (0 < p ∧ p ≤ N) := by
      intro h
      apply hi
      exact Finset.mem_map.mpr ⟨.inl ⟨p - 1, by omega⟩, Finset.mem_univ _,
        congrArg Sum.inl (show p - 1 + 1 = p by omega)⟩
    simp [flagFiniteCoordinates, hp]
  | inr p =>
    have hp : ¬ (0 < p ∧ p ≤ N) := by
      intro h
      apply hi
      exact Finset.mem_map.mpr ⟨.inr ⟨p - 1, by omega⟩, Finset.mem_univ _,
        congrArg Sum.inr (show p - 1 + 1 = p by omega)⟩
    simp [flagFiniteCoordinates, hp]

private theorem flagFiniteCoordinates_monomial (N : ℕ) (a : (ℕ ⊕ ℕ) →₀ ℕ) (z : ℤ) :
    flagFiniteCoordinates N (monomial a z) = C z *
      ((∏ j : Fin N, X (Sum.inl j) ^ a (Sum.inl (j.val + 1))) *
        ∏ j : Fin N, X (Sum.inr j) ^ a (Sum.inr (j.val + 1))) := by
  let S := Finset.univ.map (literalIndex N)
  let f (i : ℕ ⊕ ℕ) := flagFiniteCoordinates N (X i) ^ a i
  have hz : flagFiniteCoordinates N (C z) = C z := by simp [flagFiniteCoordinates]
  rw [monomial_eq, map_mul, hz, Finsupp.prod, map_prod]
  simp only [map_pow]
  congr 1
  change (∏ i ∈ a.support, f i) = _
  calc
    _ = ∏ i ∈ a.support ∪ S, f i := by
      refine Finset.prod_subset Finset.subset_union_left fun i _ hi => ?_
      simp [f, Finsupp.notMem_support_iff.mp hi]
    _ = ∏ i ∈ S, f i := by
      symm
      refine Finset.prod_subset Finset.subset_union_right fun i _ hi => ?_
      simp [f, flagFiniteCoordinates_X_of_notMem N i hi]
    _ = _ := by
      change (∏ i ∈ Finset.univ.map (literalIndex N), f i) = _
      rw [Finset.prod_map, Fintype.prod_sum_type]
      simp only [f, flagFiniteCoordinates_X_literal]
      rfl

/-- Evaluate a polynomial in the literal alphabets using the two complete flag families. -/
def flagWeightEval {N : ℕ} {R : Type*} [Ring R] (c : Bool → Fin N → R)
    (hc : ∀ i j, Commute (flagRootFamily c i) (flagRootFamily c j)) : WeightPoly →+* R :=
  (commutingEval (flagRootFamily c) hc).comp (flagFiniteCoordinates N)

/-- In the literal-alphabet evaluation, `x_(j+1)` is the `j`-th first-flag root. -/
@[simp] theorem flagWeightEval_xVar {N : ℕ} {R : Type*} [Ring R] (c : Bool → Fin N → R)
    (hc : ∀ i j, Commute (flagRootFamily c i) (flagRootFamily c j)) (j : Fin N) :
    flagWeightEval c hc (xVar (j.val + 1)) = c false j := by
  change commutingEval (flagRootFamily c) hc
    (flagFiniteCoordinates N (X (literalIndex N (.inl j)))) = _
  rw [flagFiniteCoordinates_X_literal, commutingEval_X]
  rfl

/-- In the literal-alphabet evaluation, `u_(j+1)` is the `j`-th second-flag root. -/
@[simp] theorem flagWeightEval_uVar {N : ℕ} {R : Type*} [Ring R] (c : Bool → Fin N → R)
    (hc : ∀ i j, Commute (flagRootFamily c i) (flagRootFamily c j)) (j : Fin N) :
    flagWeightEval c hc (uVar (j.val + 1)) = c true j := by
  change commutingEval (flagRootFamily c) hc
    (flagFiniteCoordinates N (X (literalIndex N (.inr j)))) = _
  rw [flagFiniteCoordinates_X_literal, commutingEval_X]
  rfl

private theorem flagWeightEval_monomial {N : ℕ} {R : Type*} [Ring R] (c : Bool → Fin N → R)
    (hc : ∀ i j, Commute (flagRootFamily c i) (flagRootFamily c j))
    (a : (ℕ ⊕ ℕ) →₀ ℕ) (z : ℤ) :
    flagWeightEval c hc (monomial a z) = z •
      ((List.ofFn fun j => c false j ^ a (Sum.inl (j.val + 1))).prod *
        (List.ofFn fun j => c true j ^ a (Sum.inr (j.val + 1))).prod) := by
  simp only [flagWeightEval, RingHom.comp_apply, flagFiniteCoordinates_monomial, map_mul,
    ← Fin.prod_ofFn, map_list_prod, List.map_ofFn, Function.comp_def, map_pow, commutingEval_X,
    flagRootFamily, Sum.elim_inl, Sum.elim_inr, zsmul_eq_mul]
  congr 1
  exact map_intCast _ _

/-- The ordered coefficient sum in the flag input evaluates by the commuting-root ring map. -/
theorem evalOnFundamental_eq_flagWeightEval {X : Scheme} [IsNoetherian X] [IsIntegral X]
    {N : ℕ} (c : Bool → Fin N → AddMonoid.End (Chow.Group X))
    (hc : ∀ i j, Commute (flagRootFamily c i) (flagRootFamily c j)) (p : WeightPoly) :
    evalOnFundamental (c false) (c true) p = flagWeightEval c hc p (fundamental X) := by
  conv_rhs => rw [as_sum p]
  rw [map_sum]
  have he (f : ((ℕ ⊕ ℕ) →₀ ℕ) → AddMonoid.End (Chow.Group X)) :
      (∑ a ∈ p.support, f a) (fundamental X) = ∑ a ∈ p.support, f a (fundamental X) :=
    AddMonoidHom.finsetSum_apply _ _ _
  rw [he, evalOnFundamental]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [flagWeightEval_monomial]
  exact (AddMonoidHom.zsmul_apply _ _ _).symm

/-- Translating matrix characters to literal variables and then restricting to the complete
flag alphabets is precisely renaming along the two prefix inclusions. -/
theorem flagFiniteCoordinates_matrixBasisToWeightPoly {n N : ℕ} (hr : n - 1 ≤ N)
    (P : MvPolynomial (MatrixBasis n) ℤ) :
    flagFiniteCoordinates N (matrixBasisToWeightPoly P) = rename (flagPrefixIndex hr) P := by
  change ((flagFiniteCoordinates N).comp matrixBasisToWeightPoly.toRingHom) P = _
  apply DFunLike.congr_fun (g := (rename (flagPrefixIndex hr)).toRingHom) _ P
  apply MvPolynomial.ringHom_ext
  · intro z
    change ((flagFiniteCoordinates N).comp matrixBasisToWeightPoly.toRingHom) (z : _) =
      (rename (flagPrefixIndex hr)).toRingHom (z : _)
    simp only [map_intCast]
  · intro i
    change flagFiniteCoordinates N (rename (Sum.map (fun p => p.val + 1) (fun k => k.val + 1))
      (X i)) = rename (flagPrefixIndex hr) (X i)
    rw [rename_X, rename_X]
    have h : Sum.map (fun p => p.val + 1) (fun k => k.val + 1) i =
        literalIndex N (flagPrefixIndex hr i) := by
      cases i <;> rfl
    rw [h, flagFiniteCoordinates_X_literal]

/-- The literal-alphabet operator of a finite matrix polynomial uses exactly the
commuting operators of the two prefixes. -/
theorem flagWeightEval_matrixBasisToWeightPoly {n N : ℕ} {R : Type*} [Ring R]
    (hr : n - 1 ≤ N) (c : Bool → Fin N → R)
    (hc : ∀ i j, Commute (flagRootFamily c i) (flagRootFamily c j))
    (P : MvPolynomial (MatrixBasis n) ℤ) :
    flagWeightEval c hc (matrixBasisToWeightPoly P) =
      commutingEval (flagPrefixRoots hr c) (flagPrefixRoots_commute hr c hc) P := by
  rw [flagWeightEval, RingHom.comp_apply, flagFiniteCoordinates_matrixBasisToWeightPoly hr,
    commutingEval_rename]
  rfl

/-- The ordered flag evaluation of a lifted matrix polynomial is its finite evaluation
on the fundamental class, with the same commuting operators as in the tower push formula. -/
theorem evalOnFundamental_matrixBasisToWeightPoly {X : Scheme} [IsNoetherian X] [IsIntegral X]
    {n N : ℕ} (hr : n - 1 ≤ N) (c : Bool → Fin N → AddMonoid.End (Chow.Group X))
    (hc : ∀ i j, Commute (flagRootFamily c i) (flagRootFamily c j))
    (P : MvPolynomial (MatrixBasis n) ℤ) :
    evalOnFundamental (c false) (c true) (matrixBasisToWeightPoly P) =
      commutingEval (flagPrefixRoots hr c) (flagPrefixRoots_commute hr c hc) P (fundamental X) := by
  rw [evalOnFundamental_eq_flagWeightEval c hc, flagWeightEval_matrixBasisToWeightPoly hr]

/-- The flag positivity input lifts the effective finite evaluation to its polynomial
expansion in size `N` and to stable product-Schubert positivity. -/
theorem flagProductExpansion_of_matrixEval_effective (hflag : FlagPositivityInput)
    {n N : ℕ} (F : Model Bool N) (c : Bool → Fin N → AddMonoid.End (Chow.Group F.X))
    (ht : IsTautologicalAction F c)
    (hc : ∀ i j, Commute (flagRootFamily c i) (flagRootFamily c j))
    (hr : n - 1 ≤ N) (P : MvPolynomial (MatrixBasis n) ℤ) (hN : n + P.totalDegree ≤ N)
    (he : IsEffective (commutingEval (flagPrefixRoots hr c) (flagPrefixRoots_commute hr c hc) P
      (fundamental F.X))) :
    TwoFlagExpansion n N (matrixBasisToWeightPoly P) ∧
      SchubertProductPositive n (matrixBasisToWeightPoly P) := by
  refine hflag.2.2.2 F c ht _ (Connections.uses_matrixBasis_variables P) ?_ ?_
  · exact (Nat.add_le_add_left (totalDegree_rename_le _ _) n).trans hN
  · rwa [evalOnFundamental_matrixBasisToWeightPoly hr c hc]

/-- Effectivity of the tower evaluation in the actual tautological roots implies
stable product-Schubert positivity for the polynomial in the displayed variables. -/
theorem schubertProductPositive_of_matrixEval_effective (hflag : FlagPositivityInput)
    {n N : ℕ} (F : Model Bool N) (c : Bool → Fin N → AddMonoid.End (Chow.Group F.X))
    (ht : IsTautologicalAction F c) (hr : n - 1 ≤ N)
    (P : MvPolynomial (MatrixBasis n) ℤ) (hN : n + P.totalDegree ≤ N)
    (he : IsEffective (commutingEval (flagPrefixRoots hr c)
      (flagPrefixRoots_commute hr c (flagRootFamily_commute_of_tautological F c ht)) P
      (fundamental F.X))) : SchubertProductPositive n (matrixBasisToWeightPoly P) :=
  (flagProductExpansion_of_matrixEval_effective hflag F c ht
    (flagRootFamily_commute_of_tautological F c ht) hr P hN he).2

end TasepSchubert.Geometry
