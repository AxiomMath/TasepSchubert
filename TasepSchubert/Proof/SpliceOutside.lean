/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.SpliceLengths
public import TasepSchubert.Proof.Encoding
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Sub.Unbundled.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Data.Finset.Filter
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Order.Interval.Finset.Defs
import TasepSchubert.Definitions
import TasepSchubert.Defs.Moves
import TasepSchubert.Defs.Residue
import TasepSchubert.Defs.Spectral
import TasepSchubert.Proof.Splice

/-!
# Outside factors before and after crossing the prefix

Factor the rotated old product and the final new product around the same symmetric polynomial.
-/

public section

namespace TasepSchubert.SpectralProof

open scoped BigOperators
open MvPolynomial

/-- Renaming sends a univariate factor to its evaluation at the renamed site. -/
private theorem rename_atSite {n : ℕ} (e : Fin n → Fin n) (c : Fin n)
    (f : Polynomial WeightPoly) : rename e (atSite c f) = atSite (e c) f := by
  have he : (rename (R := WeightPoly) e).toRingHom.comp (atSite c) = atSite (e c) := by
    apply Polynomial.ringHom_ext <;> simp [atSite]
  exact DFunLike.congr_fun he f

/-- Rename a product of evaluations and index it by the destination sites. -/
private theorem rename_siteProd {n : ℕ} (e : Equiv.Perm (Fin n))
    (f : Fin n → Polynomial WeightPoly) :
    rename e (∏ c, atSite c (f c)) = ∏ c, atSite c (f (e.symm c)) := by
  simp only [map_prod, rename_atSite]
  exact Fintype.prod_equiv e _ _ (fun c => by rw [e.symm_apply_apply])

/-- The one-based label tail used in the chain numerator and denominator. -/
private noncomputable def labelTail (n k : ℕ) : Polynomial WeightPoly :=
  ∏ h ∈ Finset.Ioc k n, Q n h

/-- Evaluating the univariate label tail gives the chain's site factor. -/
private theorem atSite_labelTail {n : ℕ} (k : ℕ) (c : Fin n) :
    atSite c (labelTail n k) = rootTail (vVar n) k c := by
  simp [labelTail, rootTail, Q, atSite]

/-- The labels after a fixed initial segment are exactly the labels outside it. -/
private theorem suffix_of_fixesPrefix {n k : ℕ} (v : Equiv.Perm (Fin n))
    (hv : FixesPrefix k v) (c : Fin n) (hc : c.val < k) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin n => c < i), Q n ((v i).val + 1)) =
      labelTail n (c.val + 1) := by
  have htail (i : Fin n) : c < i ↔ c < v i := by
    have hfix := hv.of_le (show c.val + 1 ≤ k by omega)
    exact ⟨fun hi => hfix.symm.le_site (i := i) hi, fun hi => by
      change c.val + 1 ≤ i.val
      simpa only [v.symm_apply_apply] using hfix.le_site (i := v i) hi⟩
  unfold labelTail
  calc
    _ = ∏ i ∈ Finset.univ.filter (fun i : Fin n => c < i), Q n (i.val + 1) := by
      apply Finset.prod_equiv v
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using htail
      · intro i _
        rfl
    _ = _ := by
      apply Finset.prod_bij (fun i _ => i.val + 1)
      · intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · intro i _ j _ hij
        exact Fin.ext (by omega)
      · intro j hj
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hj
        exact ⟨⟨j - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change c.val < j - 1
          omega⟩, by change j - 1 + 1 = j; omega⟩
      · intro i _
        rfl

/-- At and after the insertion site, the old suffix loses exactly the new moved label. -/
private theorem suffix_move {n : ℕ} (v : Equiv.Perm (Fin n)) (r c : Fin n)
    (hr : 0 < r.val) (hc : r ≤ c) :
    Q n ((v ⟨n - 1, by omega⟩).val + 1) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => c < i), Q n ((move r.val v i).val + 1)) =
    ∏ i ∈ Finset.univ.filter (fun i : Fin n => (⟨c.val - 1, by omega⟩ : Fin n) < i),
      Q n ((v i).val + 1) := by
  let s := Finset.univ.filter (fun i : Fin n => c < i)
  have hrs : r ∉ s := fun hm => (not_lt_of_ge hc) (Finset.mem_filter.mp hm).2
  calc
    _ = ∏ i ∈ insert r s, Q n ((move r.val v i).val + 1) := by
      rw [Finset.prod_insert hrs]
      change _ = Q n ((v (movePositions n r.val r)).val + 1) * _
      rw [show movePositions n r.val r = ⟨n - 1, by omega⟩ from
        Fin.ext (by rw [movePositions_val, ite_eq_right (lt_irrefl _), ite_eq_left rfl])]
    _ = _ := by
      apply Finset.prod_equiv (movePositions n r.val)
      · intro i
        simp only [s, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.lt_def, movePositions_val]
        by_cases hir : i.val < r.val
        · rw [ite_eq_left hir, or_iff_right (ne_of_lt (show i < r from hir))]
          omega
        · rw [ite_eq_right hir]
          by_cases hi : i = r
          · subst i
            rw [ite_eq_left rfl]
            exact iff_of_true (Or.inl rfl) (tsub_lt_tsub_right_of_le
              (le_trans (show 1 ≤ r.val from hr) (show r.val ≤ c.val from hc)) c.isLt)
          · have hne : i.val ≠ r.val := fun e => hi (Fin.ext e)
            rw [ite_eq_right hne, or_iff_right hi]
            omega
      · intro i _
        rfl

/-- Appending a moved label adds its factor to the product of moved-label factors. -/
private theorem Qw_snoc {m n : ℕ} (hs : Fin m → Fin n) (h : Fin n) :
    Qw (snoc hs h) = Qw hs * Q n (h.val + 1) := by
  simp [Qw, Fin.prod_univ_castSucc]

/-- An interval of sites can be indexed by `Fin k` with a fixed offset. -/
private theorem prod_siteInterval {A : Type*} [CommMonoid A] {n k d : ℕ}
    (hd : d + k ≤ n) (f : Fin n → A) :
    (∏ i : Fin k, f ⟨i.val + d, by omega⟩) =
      ∏ c : Fin n, if d ≤ c.val ∧ c.val < d + k then f c else 1 := by
  rw [← Finset.prod_filter]
  apply Finset.prod_bij (fun i _ => ⟨i.val + d, by omega⟩)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
  · intro i _ j _ hij
    exact Fin.ext (by have := congrArg Fin.val hij; dsimp at this; omega)
  · intro c hc
    have hc' := (Finset.mem_filter.mp hc).2
    exact ⟨⟨c.val - d, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro i _
    rfl

/-- In the chain input with seed one, only the nonzero sites of the prefix contribute. -/
private theorem chainInput_prod {n : ℕ} (r : Fin n) :
    chainInput r (vVar n) 1 =
      ∏ c : Fin n, if 0 < c.val ∧ c ≤ r then rootTail (vVar n) c.val c else 1 := by
  simp only [chainInput, Polynomial.eval₂_one, one_mul]
  rw [prod_siteInterval (d := 1) (by have := r.isLt; omega)
    (fun c => rootTail (vVar n) c.val c)]
  apply Finset.prod_congr rfl
  intro c _
  have he : (1 ≤ c.val ∧ c.val < 1 + r.val) ↔ (0 < c.val ∧ c ≤ r) := by omega
  simp only [he]

/-- In the chain denominator, the final prefix site uses the same cutoff as its predecessor. -/
private theorem chainDenominator_prod {n : ℕ} (r : Fin n) :
    chainDenominator r (vVar n) =
      ∏ c : Fin n, if c < r then rootTail (vVar n) (c.val + 1) c
        else if c = r then rootTail (vVar n) r.val c else 1 := by
  have hx : rootTail (vVar n) r.val r =
      ∏ c : Fin n, if c = r then rootTail (vVar n) r.val c else 1 := by
    rw [Finset.prod_eq_single r] <;> simp_all
  have he := prod_siteInterval (d := 0) (k := r.val) (n := n) (by omega)
    (fun c => rootTail (vVar n) (c.val + 1) c)
  simp only [Nat.add_zero, Nat.zero_add, Nat.zero_le, true_and] at he
  rw [chainDenominator, he, hx, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  by_cases hcr : c < r
  · simp [hcr, show c.val < r.val from hcr, ne_of_lt hcr]
  · simp [hcr, show ¬c.val < r.val from hcr]

/-- Under inverse rotation, any nonzero site has the previous site as its source. -/
private theorem rotate_source {n : ℕ} (c : Fin n) (hc : 0 < c.val) :
    (finRotate n).symm c = ⟨c.val - 1, by omega⟩ := by
  have : NeZero n := c.neZero
  exact Fin.ext (coe_finRotate_symm_of_ne_zero (fun h => by
    have e := congrArg Fin.val h
    change c.val = 0 at e
    omega))

/-- Under inverse rotation, site zero has the last site as its source. -/
private theorem rotate_source_zero {n : ℕ} (hn : 0 < n) :
    (finRotate n).symm ⟨0, hn⟩ = ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    apply (finRotate (n + 1)).injective
    rw [Equiv.apply_symm_apply]
    simpa using (finRotate_last' (n := n)).symm

/-- The two outside products have the same stationary part and the indicated varying frames. -/
@[tasep_schubert "lem_coeff_outside"]
theorem outsideEndpoints {m n : ℕ} (v : Equiv.Perm (Fin n)) (t : Fin m → ℕ)
    (hs : Fin m → Fin n) (r : Fin n) (hr : 0 < r.val) (hv : FixesPrefix r.val v)
    (ht : ∀ i, r.val ≤ t i ∧ t i < n) :
    let h := v ⟨n - 1, by omega⟩
    let U := outside v t hs r.val
    MvPolynomial.rename (finRotate n) (siteFactors v t hs) = U * frame r.val 0 h *
      atSite ⟨0, by omega⟩ (P (n - 1 - (active n t).card)) * chainInput r (vVar n) 1 ∧
    siteFactors (move r.val v) (snoc t r.val) (snoc hs h) =
      U * frame r.val r.val h * chainDenominator r (vVar n) ∧
    ∀ (i j : Fin n), j.val = i.val + 1 → j ≤ r →
      MvPolynomial.rename (Equiv.swap i j) U = U := by
  have hn := r.isLt
  let last : Fin n := ⟨n - 1, by omega⟩
  let zero : Fin n := ⟨0, by omega⟩
  let h := v last
  let U := outside v t hs r.val
  let f := P (n - 1 - (active n t).card)
  change rename (finRotate n) (siteFactors v t hs) =
      U * frame r.val 0 h * atSite zero f * chainInput r (vVar n) 1 ∧
    siteFactors (move r.val v) (snoc t r.val) (snoc hs h) =
      U * frame r.val r.val h * chainDenominator r (vVar n) ∧
    ∀ i j : Fin n, j.val = i.val + 1 → j ≤ r → rename (Equiv.swap i j) U = U
  obtain ⟨_, _, _, _, hlast, hprefix, hoff⟩ := spliceLengths t r hr ht
  refine ⟨?_, ?_, ?_⟩
  · -- Compare the old factors after reindexing by the rotated sites.
    have hf : atSite zero f = ∏ c : Fin n, if c = zero then atSite c f else 1 := by
      rw [Finset.prod_eq_single zero] <;> simp_all
    unfold siteFactors U outside frame
    rw [rename_siteProd, chainInput_prod, hf]
    simp only [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro c _
    rcases eq_or_ne c zero with rfl | hc
    · have hz : zero.val = 0 := rfl
      have hsuf :
          (Finset.univ.filter (fun i : Fin n => (⟨n - 1, by omega⟩ : Fin n) < i)) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _ hi
        change n - 1 < i.val at hi
        omega
      rw [rotate_source_zero, hlast, Qwc, hsuf]
      have hp : P 0 = 1 := by simp [P]
      simp only [Finset.prod_empty, mul_one, hz, Nat.zero_le, lt_irrefl, false_and,
        ite_true, ite_false, hp, map_one, map_mul, f]
      exact mul_comm _ _
    · have hc0 : 0 < c.val := Nat.pos_of_ne_zero (fun e => hc (Fin.ext e))
      rw [rotate_source c hc0]
      by_cases hcr : c ≤ r
      · let p : Fin n := ⟨c.val - 1, by omega⟩
        have hp : p.val < r.val := by dsimp [p]; omega
        have hp' : p ≤ r := le_of_lt hp
        have hpc : p.val + 1 = c.val := by dsimp [p]; omega
        change atSite c (P _ * Qwc v hs p) = _
        rw [(hprefix p hp').1, Qwc, suffix_of_fixesPrefix v hv p hp, hpc]
        simp [Nat.ne_of_gt hc0, hc0, hc, hcr, show c.val ≤ r.val from hcr,
          p, ← atSite_labelTail, map_mul]
        ac_rfl
      · simp [show ¬c.val ≤ r.val from hcr, hcr, hc, Nat.ne_of_gt hc0]
  · -- At and after the insertion site, the new moved factor restores the old suffix.
    unfold siteFactors U outside frame
    rw [chainDenominator_prod]
    simp only [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro c _
    rcases lt_trichotomy c r with hcr | he | hrc
    · rw [(hprefix c hcr.le).2, Qwc, Qw_snoc,
        suffix_of_fixesPrefix (move r.val v) hv.move c hcr]
      simp [show c.val < r.val from hcr, show c.val ≤ r.val from hcr.le,
        hcr, ← atSite_labelTail, map_mul]
      ac_rfl
    · subst c
      let p : Fin n := ⟨r.val - 1, by omega⟩
      have hp : p.val < r.val := by dsimp [p]; omega
      have hpr : p.val + 1 = r.val := by dsimp [p]; omega
      rw [(hprefix r le_rfl).2, Qwc, Qw_snoc, mul_assoc, suffix_move v r r hr le_rfl]
      change atSite r (P r.val * (Qw hs *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => p < i), Q n ((v i).val + 1))) = _
      rw [suffix_of_fixesPrefix v hv p hp, hpr]
      simp [← atSite_labelTail, map_mul]
      ac_rfl
    · rw [hoff c hrc, Qwc, Qw_snoc, mul_assoc, suffix_move v r c hr hrc.le]
      have hnot : ¬c.val ≤ r.val := not_le_of_gt hrc
      have hnot' : ¬c.val < r.val := not_lt_of_ge hrc.le
      simp [hnot, hnot', show c.val ≠ r.val from (ne_of_gt hrc : c ≠ r) ∘ Fin.ext,
        ne_of_gt hrc, not_lt_of_ge hrc.le, Qwc]
  · -- The two swapped sites carry the same univariate factor of `U`.
    intro i j hij hj
    have hi : i ≤ r := by change i.val ≤ r.val; change j.val ≤ r.val at hj; omega
    unfold U outside
    rw [rename_siteProd]
    apply Finset.prod_congr rfl
    intro c _
    rcases eq_or_ne c i with rfl | hci
    · simp [hi, hj]
    rcases eq_or_ne c j with rfl | hcj
    · simp [hi, hj]
    · rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hci hcj]

end TasepSchubert.SpectralProof
