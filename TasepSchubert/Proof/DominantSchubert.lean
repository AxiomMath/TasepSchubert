/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Inputs
public import TasepSchubert.Defs.Schubert
public import TasepSchubert.Defs.CombinatorialInputs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring
import TasepSchubert.Proof.DominantCode

/-!
# The double Schubert polynomial of a dominant permutation

The first-ascent recursion stays within the dominant diagrams. Removing the box added by an
ascent is a divided difference: the two equal rows it leaves behind are symmetric in the two
row variables. No Schubert calculus input is needed.
-/

public section

namespace TasepSchubert

open Finset MvPolynomial

/-- The product of the linear factors in a sequence of left-justified rows. -/
private noncomputable def diagram {N : ℕ} (c : Fin N → ℕ) : WeightPoly :=
  ∏ j, ∏ k ∈ range (c j), jumpRate (j.val + 1) (k + 1)

/-- The diagram of the reverse permutation is the whole staircase. -/
private theorem diagram_reverse (N : ℕ) :
    diagram (schubertLehmerCode (Fin.revPerm : Equiv.Perm (Fin N))) = doubleSchubertLongest N := by
  have hcode (i : Fin N) : schubertLehmerCode Fin.revPerm i = N - 1 - i.val := by
    rw [← Fin.card_Ioi i]
    apply congrArg Finset.card
    ext j
    simp [Fin.revPerm]
  unfold diagram doubleSchubertLongest
  simp only [hcode, prod_sigma']
  apply prod_bij (fun a _ => (a.1.val + 1, a.2 + 1))
  · rintro ⟨i, k⟩ h
    simp only [mem_sigma, mem_range, mem_univ, true_and] at h
    apply mem_schubertRatePairs.mpr
    change 0 < i.val + 1 ∧ 0 < k + 1 ∧ i.val + 1 + (k + 1) ≤ N
    omega
  · rintro ⟨i, k⟩ _ ⟨j, l⟩ _ h
    simp_all [Fin.ext_iff]
  · rintro ⟨i, k⟩ h
    obtain ⟨hi, hk, hik⟩ := mem_schubertRatePairs.mp h
    refine ⟨⟨⟨i - 1, by omega⟩, k - 1⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_univ, true_and, mem_range]
      omega
    · simp [Nat.sub_add_cancel hi, Nat.sub_add_cancel hk]
  · intro a _
    rfl

/-- Lengthening row `i` appends one jump rate. -/
private theorem diagram_inc {N : ℕ} (c : Fin N → ℕ) (i : Fin N) :
    diagram (fun j => c j + if j = i then 1 else 0) =
      diagram c * jumpRate (i.val + 1) (c i + 1) := by
  unfold diagram
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ (mem_univ i)]
  simp only [ite_true, prod_range_succ, mul_assoc]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [ite_eq_right (mem_erase.mp hj).1, add_zero]

/-- Exchanging two equally long rows does not change their product. -/
private theorem diagram_swap {N : ℕ} (c : Fin N → ℕ) {i j : Fin N} (hc : c i = c j) :
    rename (Equiv.swap (.inl (i.val + 1)) (.inl (j.val + 1))) (diagram c) = diagram c := by
  classical
  let e (l : Fin N) := (Sum.inl (l.val + 1) : ℕ ⊕ ℕ)
  have hinj : Function.Injective e := fun _ _ h => Fin.ext (Nat.add_right_cancel (Sum.inl.inj h))
  have he (l : Fin N) : Equiv.swap (e i) (e j) (e l) = e (Equiv.swap i j l) := by
    by_cases hi : l = i
    · simp [hi]
    by_cases hj : l = j
    · simp [hj]
    rw [Equiv.swap_apply_of_ne_of_ne (hinj.ne hi) (hinj.ne hj), Equiv.swap_apply_of_ne_of_ne hi hj]
  have hlen (l : Fin N) : c ((Equiv.swap i j) l) = c l := by
    by_cases hi : l = i
    · simp [hi, hc]
    by_cases hj : l = j
    · simp [hj, hc]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  unfold diagram
  rw [map_prod]
  refine (prod_congr rfl fun l _ => ?_).trans (Equiv.prod_comp (Equiv.swap i j)
    (fun l => ∏ k ∈ range (c l), jumpRate (l.val + 1) (k + 1)))
  rw [hlen, map_prod]
  apply prod_congr rfl
  intro k _
  simp only [jumpRate, xVar, uVar, map_add, rename_X]
  rw [he, Equiv.swap_apply_of_ne_of_ne (x := Sum.inr (k + 1)) (by simp) (by simp)]

/-- A divided difference removes the single extra box at a pair of equal rows. -/
private theorem diagram_dd (p k : ℕ) (f : WeightPoly)
    (hf : rename (Equiv.swap (.inl p) (.inl (p + 1))) f = f) :
    dividedDifferenceX p (f * jumpRate p k) = f := by
  let a := (Sum.inl p : ℕ ⊕ ℕ)
  let b := (Sum.inl (p + 1) : ℕ ⊕ ℕ)
  have hab : a ≠ b := by simp [a, b]
  have hx : (X a - X b : WeightPoly) ≠ 0 := sub_ne_zero.mpr (MvPolynomial.X_injective.ne hab)
  apply mul_left_cancel₀ hx
  change rename (Equiv.swap a b) f = f at hf
  rw [dividedDifferenceX, mul_dividedDifference hab, map_mul, hf]
  dsimp only [a, b]
  simp only [jumpRate, xVar, uVar, map_add, rename_X, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne (x := Sum.inr k) (by simp) (by simp)]
  ring

/-- Following successive first ascents proves the diagram identity for every dominant word. -/
private theorem dominant_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hd : Antitone (schubertLehmerCode σ)) :
    doubleSchubert σ = diagram (schubertLehmerCode σ) := by
  classical
  by_cases ha : ∃ i : Fin n, σ i.castSucc < σ i.succ
  · let i := Fin.find _ ha
    have hi : σ i.castSucc < σ i.succ := Fin.find_spec ha
    have hmin : ∀ j < i, ¬ σ j.castSucc < σ j.succ := (Fin.find_eq_iff ha).mp rfl |>.2
    have hswap := lehmerCode_swap_ascent_dominant σ i hd hi
    rw [doubleSchubert_first_ascent hi hmin,
      dominant_succ _ (lehmerCode_antitone_swap_first σ i hd hi hmin),
      funext hswap, diagram_inc]
    apply diagram_dd
    exact diagram_swap _ (i := i.castSucc) (j := i.succ)
      ((lehmerCode_le_of_ascent σ i hi).antisymm (hd i.castSucc_lt_succ.le))
  · have hs : StrictAnti σ := Fin.strictAnti_iff_succ_lt.mpr fun i =>
      lt_of_le_of_ne (le_of_not_gt fun h => ha ⟨i, h⟩) (σ.injective.ne i.castSucc_lt_succ.ne')
    have hm : StrictMono (fun i => (σ i).rev) := fun _ _ hij => Fin.rev_strictAnti (hs hij)
    have he : σ = Fin.revPerm := Equiv.ext fun i => by
      simpa using congrArg Fin.rev (hm.apply_eq (x := i))
    rw [he, doubleSchubert_longest, diagram_reverse]
termination_by ∑ j, (n + 1 - schubertLehmerCode σ j)
decreasing_by
  change (∑ j, (n + 1 - schubertLehmerCode (σ * Equiv.swap i.castSucc i.succ) j)) < _
  simp only [hswap]
  apply sum_lt_sum
  · intro j _
    exact Nat.sub_le_sub_left (Nat.le_add_right _ _) _
  · refine ⟨i.castSucc, mem_univ _, ?_⟩
    have hlt : schubertLehmerCode σ i.castSucc < n + 1 := by
      calc
        _ < (univ : Finset (Fin (n + 1))).card := ?_
        _ = n + 1 := by simp
      apply card_lt_card
      refine (ssubset_iff_of_subset (filter_subset ..)).mpr ?_
      exact ⟨i.castSucc, mem_univ _, by simp⟩
    simp only [ite_true]
    omega

/-- The dominant product formula for double Schubert polynomials, proved from their
divided-difference definition. -/
theorem doubleSchubert_dominant : ∀ {N : ℕ} (σ : Equiv.Perm (Fin N))
    (_hσ : Antitone (schubertLehmerCode σ)),
    doubleSchubert σ = ∏ p : Fin N,
      ∏ k ∈ Finset.range (schubertLehmerCode σ p), jumpRate (p.val + 1) (k + 1) := by
  intro N σ hd
  cases N with
  | zero =>
    have he : σ = Fin.revPerm := Subsingleton.elim ..
    rw [he, doubleSchubert_longest, ← diagram_reverse]
    rfl
  | succ n => exact dominant_succ σ hd

end TasepSchubert
