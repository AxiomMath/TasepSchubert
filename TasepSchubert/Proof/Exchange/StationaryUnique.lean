/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import Mathlib.Logic.Relation
import TasepSchubert.Attr
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness of normalized stationary weights

At the specialization where each allowed rate is `h - p`, the incoming and outgoing total
rates agree by telescoping around the ring. A maximum propagates backwards along any
incoming positive-rate edge. Among the maximizers, choose the permutation maximizing
`∑ i, i * w i`: swapping a non-wrapping descent would increase this second statistic.
Thus the identity attains the maximum. The normalized balance matrix is injective at this
specialization, so its polynomial determinant is nonzero.
-/

public section

open scoped BigOperators

namespace TasepSchubert

/-- The difference of the labels across a clockwise bond. -/
private def labelGap {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : ℚ :=
  ((w (nextSite i)).val : ℚ) - (w i).val

/-- Evaluate at `x_p = -p` and `u_k = n + 1 - k`. -/
private noncomputable def evalLabelGap (n : ℕ) : WeightPoly →+* ℚ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℚ)
    (Sum.elim (fun p => -(p : ℚ)) (fun k => (n : ℚ) + 1 - k))

/-- The outgoing rate is the positive part of the bond difference. -/
private theorem evalLabelGap_outgoing {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    evalLabelGap n (outgoingRate w i) = max 0 (labelGap w i) := by
  have hidx : n + 1 - ((w (nextSite i)).val + 1) = n - (w (nextSite i)).val := by omega
  unfold outgoingRate labelGap
  split_ifs with h
  · have hlt : (w i).val < (w (nextSite i)).val := h
    rw [max_eq_right (sub_nonneg.mpr (by exact_mod_cast hlt.le))]
    simp only [particleRate, jumpRate, xVar, uVar, evalLabelGap, map_add,
      MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, hidx,
      Nat.cast_sub (w (nextSite i)).isLt.le, Nat.cast_add, Nat.cast_one]
    ring
  · have hle : (w (nextSite i)).val ≤ (w i).val := le_of_not_gt h
    rw [max_eq_left (sub_nonpos.mpr (by exact_mod_cast hle)), map_zero]

/-- The incoming rate is the positive part of the opposite label difference. -/
private theorem evalLabelGap_incoming {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    evalLabelGap n (incomingRate w i) = max 0 (-labelGap w i) := by
  rw [incomingRate, evalLabelGap_outgoing]
  simp only [labelGap, swapAdjacent, Equiv.trans_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, neg_sub]

/-- The clockwise successor is the cyclic permutation of sites. -/
private theorem nextSite_eq_finRotate {n : ℕ} (i : Fin n) : nextSite i = finRotate n i := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    apply Fin.ext
    rw [coe_finRotate]
    change (i.val + 1) % (m + 1) = _
    split_ifs with hl
    · subst i
      simp
    · have hlt : i.val ≠ m := fun he => hl (Fin.ext he)
      rw [Nat.mod_eq_of_lt (show i.val + 1 < m + 1 by omega)]

/-- At this specialization the total outgoing and incoming rates coincide. -/
private theorem evalLabelGap_balanced {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (∑ i : Fin n, evalLabelGap n (outgoingRate w i)) =
      ∑ i : Fin n, evalLabelGap n (incomingRate w i) := by
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i : Fin n, labelGap w i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [evalLabelGap_outgoing, evalLabelGap_incoming]
      by_cases h : 0 ≤ labelGap w i
      · rw [max_eq_right h, max_eq_left (neg_nonpos.mpr h), sub_zero]
      · have hl := le_of_not_ge h
        rw [max_eq_left hl, max_eq_right (neg_nonneg.mpr hl), zero_sub, neg_neg]
    _ = 0 := by
      simp only [labelGap, nextSite_eq_finRotate, Finset.sum_sub_distrib]
      rw [Equiv.sum_comp (finRotate n) (fun i => ((w i).val : ℚ)), sub_self]

/-- A nonidentity permutation has a descent that does not wrap around. -/
private theorem exists_nonwrapping_descent {n : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : w ≠ Equiv.refl _) : ∃ i : Fin n, i < nextSite i ∧ w (nextSite i) < w i := by
  cases n with
  | zero => exact (hw (Equiv.ext fun i => i.elim0)).elim
  | succ n =>
    by_contra! h
    apply hw
    have hm : StrictMono w := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      have he : nextSite i.castSucc = i.succ := Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
      have hi : i.castSucc < i.succ := Nat.lt_succ_self _
      have hle := h i.castSucc (by simpa only [he] using hi)
      rw [he] at hle
      exact lt_of_le_of_ne hle (fun e => hi.ne (w.injective e))
    exact Equiv.ext (congrFun hm.eq_id)

/-- A strictly larger label farther clockwise increases this score. -/
private def sortingScore {n : ℕ} (w : Equiv.Perm (Fin n)) : ℚ :=
  ∑ i : Fin n, (i.val : ℚ) * (w i).val

/-- Swapping a non-wrapping descent strictly increases the sorting score. -/
private theorem sortingScore_lt_swap {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : i < nextSite i) (hw : w (nextSite i) < w i) :
    sortingScore w < sortingScore (swapAdjacent w i) := by
  let j := nextSite i
  let rest : Finset (Fin n) := (Finset.univ.erase i).erase j
  have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.mpr ⟨hi.ne.symm, Finset.mem_univ _⟩
  have expand (v : Equiv.Perm (Fin n)) : sortingScore v =
      (∑ k ∈ rest, (k.val : ℚ) * (v k).val) + (j.val : ℚ) * (v j).val +
        (i.val : ℚ) * (v i).val := by
    rw [sortingScore, ← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ _ hj]
  have hrest : (∑ k ∈ rest, (k.val : ℚ) * (swapAdjacent w i k).val) =
      ∑ k ∈ rest, (k.val : ℚ) * (w k).val := by
    apply Finset.sum_congr rfl
    intro k hk
    have ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
    change k ≠ nextSite i at hkj
    simp only [swapAdjacent, Equiv.trans_apply,
      Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hki).1 hkj]
  have hpos₁ : (i.val : ℚ) < j.val := by exact_mod_cast (show i.val < j.val from hi)
  have hpos₂ : ((w j).val : ℚ) < (w i).val := by
    exact_mod_cast (show (w j).val < (w i).val from hw)
  have hpos : 0 < ((j.val : ℚ) - i.val) * ((w i).val - (w j).val) :=
    mul_pos (sub_pos.mpr hpos₁) (sub_pos.mpr hpos₂)
  rw [expand, expand (swapAdjacent w i), hrest]
  rw [show swapAdjacent w i j = w i from congrArg w (Equiv.swap_apply_right i j),
    show swapAdjacent w i i = w j from congrArg w (Equiv.swap_apply_left i j)]
  nlinarith only [hpos]

/-- A maximum propagates across every incoming positive-rate bond. Among
maximizers, the largest sorting score forces the identity. -/
private theorem specialized_le_identity {n : ℕ} (f : Equiv.Perm (Fin n) → ℚ)
    (hf : ∀ w, w ≠ Equiv.refl _ →
      (∑ i : Fin n, evalLabelGap n (outgoingRate w i)) * f w =
        ∑ i : Fin n, evalLabelGap n (incomingRate w i) * f (swapAdjacent w i))
    (v : Equiv.Perm (Fin n)) : f v ≤ f (Equiv.refl _) := by
  classical
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let s := Finset.univ.filter (fun w => f w = f u)
  have hs : s.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨w, hw, hscore⟩ := s.exists_max_image sortingScore hs
  have hfu : f w = f u := (Finset.mem_filter.mp hw).2
  have hmax (z : Equiv.Perm (Fin n)) : f z ≤ f w := by
    rw [hfu]
    exact hu z (Finset.mem_univ _)
  have hid : w = Equiv.refl _ := by
    by_contra hne
    obtain ⟨i, hi, hd⟩ := exists_nonwrapping_descent hne
    have ht (j : Fin n) : 0 ≤ evalLabelGap n (incomingRate w j) *
        (f w - f (swapAdjacent w j)) :=
      mul_nonneg (by rw [evalLabelGap_incoming]; exact le_max_left _ _)
        (sub_nonneg.mpr (hmax _))
    have hz : (∑ j : Fin n, evalLabelGap n (incomingRate w j) *
        (f w - f (swapAdjacent w j))) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ← evalLabelGap_balanced w, hf w hne, sub_self]
    have hp : 0 < evalLabelGap n (incomingRate w i) := by
      rw [evalLabelGap_incoming]
      refine lt_of_lt_of_le ?_ (le_max_right _ _)
      rw [labelGap, neg_sub, sub_pos]
      exact_mod_cast (show (w (nextSite i)).val < (w i).val from hd)
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => ht j)).mp hz i
      (Finset.mem_univ i)
    have hs' : swapAdjacent w i ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hp.ne')).symm.trans
        hfu⟩
    exact (sortingScore_lt_swap w i hi hd).not_ge (hscore _ hs')
  simpa only [hid] using hmax v

/-- A specialized flux vector with zero identity entry and balance off the identity vanishes. -/
private theorem specialized_eq_zero {n : ℕ} (f : Equiv.Perm (Fin n) → ℚ)
    (h₀ : f (Equiv.refl _) = 0)
    (hf : ∀ w, w ≠ Equiv.refl _ →
      (∑ i : Fin n, evalLabelGap n (outgoingRate w i)) * f w =
        ∑ i : Fin n, evalLabelGap n (incomingRate w i) * f (swapAdjacent w i)) : f = 0 := by
  have hneg := specialized_le_identity (fun w => -f w) (fun w hw => by
    simp only [mul_neg, Finset.sum_neg_distrib, hf w hw])
  funext w
  have h₁ := specialized_le_identity f hf w
  have h₂ := hneg w
  rw [h₀] at h₁ h₂
  exact le_antisymm h₁ (by simpa using h₂)

/-- A normalized flux matrix: the identity row extracts its entry, and the other rows
compute outgoing minus incoming flux. -/
private noncomputable def balanceMatrix {A : Type*} [Ring A] {n : ℕ}
    (out inc : Equiv.Perm (Fin n) → Fin n → A) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) A := by
  classical
  exact fun w v =>
    if w = Equiv.refl _ then if v = w then 1 else 0
    else (if v = w then ∑ i, out w i else 0) -
      ∑ i, if v = swapAdjacent w i then inc w i else 0

/-- The matrix gives the specified normalization and flux equations. -/
private theorem balanceMatrix_mulVec {A : Type*} [Ring A] {n : ℕ}
    (out inc : Equiv.Perm (Fin n) → Fin n → A) (f : Equiv.Perm (Fin n) → A)
    (w : Equiv.Perm (Fin n)) : ((balanceMatrix out inc).mulVec f) w =
      if w = Equiv.refl _ then f w else
        (∑ i, out w i) * f w - ∑ i, inc w i * f (swapAdjacent w i) := by
  classical
  have hb (v : Equiv.Perm (Fin n)) (a : A) :
      (∑ z : Equiv.Perm (Fin n), (if z = v then a else 0) * f z) = a * f v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  rw [Matrix.mulVec_apply_eq_sum]
  by_cases hw : w = Equiv.refl _
  · simpa only [balanceMatrix, ite_eq_left hw, one_mul] using hb w 1
  · simp only [balanceMatrix, ite_eq_right hw, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, hb]
    rw [Finset.sum_comm]
    simp only [hb]

/-- Entrywise evaluation of the polynomial balance matrix evaluates its rates. -/
private theorem map_balanceMatrix {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    {n : ℕ} (out inc : Equiv.Perm (Fin n) → Fin n → A) :
    g.mapMatrix (balanceMatrix out inc) =
      balanceMatrix (fun w i => g (out w i)) (fun w i => g (inc w i)) := by
  classical
  ext w v : 1
  change g (balanceMatrix out inc w v) = _
  simp only [balanceMatrix, apply_ite g, map_one, map_zero, map_sub, map_sum]

/-- The polynomial balance matrix has nonzero determinant, as seen at the label-gap
specialization. -/
private theorem balanceMatrix_det_ne_zero (n : ℕ) :
    (balanceMatrix (@outgoingRate n) (@incomingRate n)).det ≠ 0 := by
  classical
  let g := evalLabelGap n
  let M := balanceMatrix (@outgoingRate n) (@incomingRate n)
  have hinj : Function.Injective (g.mapMatrix M).mulVec := by
    intro f f' he
    suffices hz : f - f' = 0 from sub_eq_zero.mp hz
    have hh := congrFun he
    rw [show M = balanceMatrix (@outgoingRate n) (@incomingRate n) from rfl,
      map_balanceMatrix] at hh
    have eq (w : Equiv.Perm (Fin n)) := hh w
    simp only [balanceMatrix_mulVec] at eq
    apply specialized_eq_zero
    · simpa only [Pi.sub_apply, sub_eq_zero, eq_self, ite_true] using eq (Equiv.refl _)
    · intro w hw
      have h := eq w
      simp only [ite_eq_right hw] at h
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_sub_iff_sub_eq_sub.mp h
  have hs : IsUnit (g.mapMatrix M).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    exact hinj
  intro hz
  apply hs.ne_zero
  rw [← RingHom.map_det, hz, map_zero]

/-- In every rank, two polynomial families with the prescribed normalization and the
stationary balance equations are equal. This is the uniqueness part of Cantini's polynomial
stationarity; existence is not needed. -/
@[tasep_schubert "lem_exchange_stationary_unique"]
theorem IsSteadyState.unique {n : ℕ} {ψ φ : Equiv.Perm (Fin n) → WeightPoly}
    (hψ : IsSteadyState ψ) (hφ : IsSteadyState φ) : ψ = φ := by
  classical
  apply Matrix.mulVec_injective_of_det_ne_zero (balanceMatrix_det_ne_zero n)
  funext w
  simp only [balanceMatrix_mulVec, hψ.2 w, hφ.2 w, sub_self]
  split_ifs with hw
  · subst w
    exact hψ.1.trans hφ.1.symm
  · rfl

namespace Exchange

/-- A clockwise jump exchanges an increasing pair. -/
@[expose] def Jump {n : ℕ} (w v : Equiv.Perm (Fin n)) : Prop :=
  ∃ i, w i < w (nextSite i) ∧ v = swapAdjacent w i

/-- Every state of the ring can reach every other by clockwise jumps. At the label-gap
specialization the graph is balanced, so the indicator of a forward-closed set is harmonic.
The stationary maximum principle then makes this indicator constant. -/
@[tasep_schubert "lem_exchange_jump_paths"]
theorem jump_reaches {n : ℕ} (u v : Equiv.Perm (Fin n)) : Relation.ReflTransGen Jump u v := by
  classical
  let f : Equiv.Perm (Fin n) → ℚ := fun w => if Relation.ReflTransGen Jump u w then 1 else 0
  let a (w : Equiv.Perm (Fin n)) (i : Fin n) := evalLabelGap n (outgoingRate w i)
  let b (w : Equiv.Perm (Fin n)) (i : Fin n) := evalLabelGap n (incomingRate w i)
  let S (i : Fin n) : Equiv.Perm (Equiv.Perm (Fin n)) :=
    Equiv.mulRight (Equiv.swap i (nextSite i))
  have hS (w : Equiv.Perm (Fin n)) (i : Fin n) : S i w = swapAdjacent w i := rfl
  have hSS (w : Equiv.Perm (Fin n)) (i : Fin n) : S i (S i w) = w := by
    ext j : 1
    exact congrArg w (Equiv.swap_apply_self i (nextSite i) j)
  have hba (w : Equiv.Perm (Fin n)) (i : Fin n) : b w i = a (S i w) i := rfl
  have hpos (w : Equiv.Perm (Fin n)) (i : Fin n) : 0 ≤ b w i := by
    change 0 ≤ evalLabelGap n (incomingRate w i)
    rw [evalLabelGap_incoming]
    exact le_max_left _ _
  have hterm (w : Equiv.Perm (Fin n)) (i : Fin n) :
      0 ≤ b w i * (f w - f (S i w)) := by
    have hzero (hn : ¬ w (nextSite i) < w i) : b w i = 0 := by
      simp only [b, incomingRate, outgoingRate, swapAdjacent, Equiv.trans_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, hn, ite_false, map_zero]
    by_cases hd : w (nextSite i) < w i
    · apply mul_nonneg (hpos _ _)
      apply sub_nonneg.mpr
      by_cases h : Relation.ReflTransGen Jump u (S i w)
      · have hw := h.tail (r := Jump) (show Jump (S i w) w from
          ⟨i, by simpa only [hS, swapAdjacent, Equiv.trans_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_right] using hd, (hSS w i).symm⟩)
        simp [f, h, hw]
      · simp only [f, h, ite_false]
        split <;> simp
    · rw [hzero hd, zero_mul]
  have hle (w : Equiv.Perm (Fin n)) :
      0 ≤ (∑ i, a w i) * f w - ∑ i, b w i * f (S i w) := by
    rw [show (∑ i, a w i) = ∑ i, b w i from evalLabelGap_balanced w, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun i _ => by simpa only [mul_sub] using hterm w i
  have hsum : (∑ w, ((∑ i, a w i) * f w - ∑ i, b w i * f (S i w))) = 0 := by
    simp only [Finset.sum_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun w i => a w i * f w),
      Finset.sum_comm (f := fun w i => b w i * f (S i w))]
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro i _
    simp only [hba]
    exact (Equiv.sum_comp (S i) (fun w => a w i * f w)).symm
  have hbal (w : Equiv.Perm (Fin n)) :
      (∑ i, a w i) * f w = ∑ i, b w i * f (swapAdjacent w i) :=
    sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hle w)).mp hsum w
      (Finset.mem_univ _))
  have hconst (w : Equiv.Perm (Fin n)) : f w = f (Equiv.refl _) := by
    apply le_antisymm (specialized_le_identity f (fun w _ => hbal w) w)
    have hneg := specialized_le_identity (fun w => -f w) (fun w _ => by
      simpa only [mul_neg, Finset.sum_neg_distrib] using congrArg Neg.neg (hbal w)) w
    exact neg_le_neg_iff.mp hneg
  have hu : f u = 1 := ite_eq_left Relation.ReflTransGen.refl
  have hv : f v = 1 := (hconst v).trans ((hconst u).symm.trans hu)
  by_contra h
  simp [f, h] at hv

end Exchange

end TasepSchubert
