/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Moves
public import TasepSchubert.Definitions
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Correctness of the move encoding

Section 3: the cyclic sets under a suffix rotation, the rate-factor removal identity, and the
inverse correspondence between bounded move counts and words beginning with `1`.
-/

@[expose] public section

open scoped BigOperators

namespace TasepSchubert

/-- A word fixing a prefix also fixes every shorter prefix. -/
theorem FixesPrefix.of_le {n s r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (hsr : s ≤ r) : FixesPrefix s w :=
  fun i hi => hw i (hi.trans_le hsr)

/-- The inverse of a permutation fixes the same prefix. -/
theorem FixesPrefix.symm {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) : FixesPrefix r w.symm := by
  intro i hi
  apply w.injective
  rw [Equiv.apply_symm_apply, hw i hi]

/-- A label outside a fixed prefix occurs outside that prefix. -/
theorem FixesPrefix.le_site {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) {i : Fin n} (hi : r ≤ i.val) : r ≤ (w.symm i).val := by
  by_contra! h
  have e := hw (w.symm i) h
  rw [Equiv.apply_symm_apply] at e
  rw [← e] at h
  omega

/-- A move preserves the fixed entries of its prefix. -/
theorem FixesPrefix.move {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) : FixesPrefix r (move r w) := by
  intro i hi
  have e : movePositions n r i = i := Fin.ext (by rw [movePositions_val, ite_eq_left hi])
  change w (movePositions n r i) = i
  rw [e, hw i hi]

/-- A move updates the position of a label by the inverse position permutation. -/
theorem site_move_val {n : ℕ} (w : Equiv.Perm (Fin n)) (r : ℕ) (i : Fin n) :
    ((move r w).symm i).val =
      if (w.symm i).val < r then (w.symm i).val
      else if (w.symm i).val + 1 = n then r else (w.symm i).val + 1 :=
  movePositions_symm_val r (w.symm i)

/-- Membership in the shared cyclic set, with the tested label presented as a `Fin` value. -/
theorem mem_cSet_iff {n r : ℕ} (w : Equiv.Perm (Fin n)) (hr : 0 < r ∧ r < n) (h : Fin n) :
    h.val + 1 ∈ cSet w r ↔ r < h.val ∧
      cyclicBetween (w.symm ⟨r, hr.2⟩) (w.symm h) (w.symm ⟨r - 1, by omega⟩) := by
  simp only [cSet, dite_eq_left hr, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, he⟩
    change i.val + 1 = h.val + 1 at he
    rwa [show i = h from Fin.ext (Nat.add_right_cancel he)] at hi
  · intro hh
    exact ⟨h, hh, rfl⟩

/-- Every member of a cyclic set is a valid one-based label greater than `r + 1`. -/
theorem mem_cSet_bounds {n r h : ℕ} (w : Equiv.Perm (Fin n)) (hh : h ∈ cSet w r) :
    r + 2 ≤ h ∧ h ≤ n := by
  by_cases hr : 0 < r ∧ r < n
  · simp only [cSet, dite_eq_left hr, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and] at hh
    obtain ⟨i, hi, he⟩ := hh
    change i.val + 1 = h at he
    have := i.isLt
    omega
  · simp [cSet, hr] at hh

/-- For a word beginning with `12⋯r`, the arc tested by `C_r` consists of the positions
strictly after the position of label `r+1`, restricted to labels greater than `r+1`. -/
theorem mem_cSet_iff_site_lt {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (hr : 0 < r ∧ r < n) (h : Fin n) :
    h.val + 1 ∈ cSet w r ↔ r < h.val ∧ w.symm ⟨r, hr.2⟩ < w.symm h := by
  rw [mem_cSet_iff w hr, and_congr_right_iff]
  intro hh
  have hstart := hw.le_site (i := ⟨r, hr.2⟩) (Nat.le_refl r)
  have hpos := hw.le_site (Nat.le_of_lt hh)
  rw [hw.symm ⟨r - 1, by omega⟩ (by dsimp; omega)]
  simp only [cyclicBetween, Fin.lt_def]
  omega

/-- If label `r+1` is also fixed, `C_r` contains every label greater than `r+1`. -/
theorem cSet_of_fixesPrefix_succ {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix (r + 1) w) (hr : 0 < r ∧ r < n) :
    cSet w r = Finset.Icc (r + 2) n := by
  ext h
  refine ⟨fun hh => Finset.mem_Icc.mpr (mem_cSet_bounds w hh), ?_⟩
  intro hh
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hh
  let i : Fin n := ⟨h - 1, by omega⟩
  have hi : i.val + 1 = h := by dsimp [i]; omega
  have hir : r < i.val := by dsimp [i]; omega
  rw [← hi, mem_cSet_iff_site_lt (hw.of_le (Nat.le_succ r)) hr,
    hw.symm ⟨r, hr.2⟩ (Nat.lt_succ_self r)]
  exact ⟨hir, hw.le_site (i := i) (Nat.succ_le_of_lt hir)⟩

/-- Right rotation of a suffix preserves the cyclic order of three sites within it. -/
private theorem cyclicBetween_suffix_rotation {n r : ℕ} (a b c : Fin n)
    (ha : r ≤ a.val) (hb : r ≤ b.val) (hc : r ≤ c.val) :
    let t := (movePositions n r).symm
    cyclicBetween (t a) (t b) (t c) ↔ cyclicBetween a b c := by
  have := a.isLt
  have := b.isLt
  have := c.isLt
  dsimp only [cyclicBetween]
  simp only [Fin.lt_def, movePositions_symm_val, ite_eq_right (Nat.not_lt_of_ge ha),
    ite_eq_right (Nat.not_lt_of_ge hb), ite_eq_right (Nat.not_lt_of_ge hc)]
  repeat' first | omega | split

/-- A move of type `r` does not change `C_s` when `s ≠ r`. -/
theorem cSet_move_of_ne {n r s : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (hsr : s ≠ r) : cSet (move r w) s = cSet w s := by
  by_cases hs : 0 < s ∧ s < n
  · by_cases hsr' : s < r
    · have h : s + 1 ≤ r := by omega
      rw [cSet_of_fixesPrefix_succ (hw.move.of_le h) hs,
        cSet_of_fixesPrefix_succ (hw.of_le h) hs]
    · have hlt : r < s := by omega
      have hmem (h : Fin n) : h.val + 1 ∈ cSet (move r w) s ↔ h.val + 1 ∈ cSet w s := by
        rw [mem_cSet_iff _ hs, mem_cSet_iff _ hs, and_congr_right_iff]
        intro hh
        exact cyclicBetween_suffix_rotation _ _ _ (hw.le_site (by dsimp; omega))
          (hw.le_site (by omega)) (hw.le_site (by dsimp; omega))
      ext h
      by_cases hh : 0 < h ∧ h ≤ n
      · let i : Fin n := ⟨h - 1, by omega⟩
        have hi : i.val + 1 = h := by dsimp [i]; omega
        rw [← hi, hmem]
      · exact iff_of_false (fun hmem' => hh (by have := mem_cSet_bounds _ hmem'; omega))
          (fun hmem' => hh (by have := mem_cSet_bounds _ hmem'; omega))
  · simp [cSet, hs]

/-- In a word beginning with `12⋯r`, the last label belongs to `C_r` if label `r+1`
is not already last. -/
theorem last_mem_cSet {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (hr : 0 < r ∧ r < n) (hlast : ((w.symm ⟨r, hr.2⟩).val + 1) < n) :
    (w ⟨n - 1, by omega⟩).val + 1 ∈ cSet w r := by
  let last : Fin n := ⟨n - 1, by omega⟩
  rw [mem_cSet_iff_site_lt hw hr (w last), Equiv.symm_apply_apply]
  refine ⟨?_, by change (w.symm ⟨r, hr.2⟩).val < n - 1; omega⟩
  by_contra! h
  rcases h.lt_or_eq with hlt | he
  · have hh := hw.symm (w last) hlt
    rw [Equiv.symm_apply_apply] at hh
    have := congrArg Fin.val hh
    change n - 1 = (w last).val at this
    omega
  · have hh : w last = ⟨r, hr.2⟩ := Fin.ext he
    have e : w.symm ⟨r, hr.2⟩ = last := (w.symm_apply_eq).mpr hh.symm
    rw [e] at hlast
    change n - 1 + 1 < n at hlast
    omega

/-- A legal move of type `r` erases exactly the old last label from `C_r`. -/
theorem cSet_move_eq_erase {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (hr : 0 < r ∧ r < n)
    (hlast : (w.symm ⟨r, hr.2⟩).val + 1 < n) :
    cSet (move r w) r = (cSet w r).erase ((w ⟨n - 1, by omega⟩).val + 1) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  ext h
  rw [Finset.mem_erase]
  by_cases hh : 0 < h ∧ h ≤ n
  · let i : Fin n := ⟨h - 1, by omega⟩
    have hi : i.val + 1 = h := by dsimp [i]; omega
    rw [← hi, mem_cSet_iff_site_lt hw.move hr, mem_cSet_iff_site_lt hw hr]
    have hne : i.val + 1 ≠ (w last).val + 1 ↔ (w.symm i).val + 1 ≠ n := by
      have he : i.val + 1 = (w last).val + 1 ↔ w.symm i = last := by
        rw [w.symm_apply_eq, Fin.ext_iff]
        omega
      refine (not_congr he).trans ?_
      simp only [ne_eq, Fin.ext_iff]
      change (w.symm i).val ≠ n - 1 ↔ _
      have := (w.symm i).isLt
      omega
    change _ ↔ i.val + 1 ≠ (w last).val + 1 ∧ _
    rw [hne]
    by_cases hit : r < i.val
    · have ha := hw.le_site (i := ⟨r, hr.2⟩) (Nat.le_refl r)
      have hb := hw.le_site (Nat.le_of_lt hit)
      simp only [hit, true_and, Fin.lt_def, site_move_val, ite_eq_right (Nat.not_lt_of_ge ha),
        ite_eq_right (Nat.not_lt_of_ge hb), ite_eq_right (Nat.ne_of_lt hlast)]
      split <;> omega
    · simp [hit]
  · exact iff_of_false (fun hm => hh (by have := mem_cSet_bounds _ hm; omega))
      (fun hm => hh (by have := mem_cSet_bounds _ hm.2; omega))

/-- The rate factors lost in a legal move of type `r` are exactly those for jumps over the old
last label by the prefix labels `1, …, r`. -/
theorem eta_move {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hr : 0 < r) (hrn : r ≤ n - 2) (hw : FixesPrefix r w)
    (hlast : (w.symm ⟨r, by omega⟩).val + 1 < n) :
    eta w = eta (move r w) * ∏ p ∈ Finset.Icc 1 r,
      particleRate n p ((w ⟨n - 1, by omega⟩).val + 1) := by
  let S := Finset.Icc 1 (n - 2)
  let f (s h : ℕ) := ∏ p ∈ Finset.Icc 1 s, particleRate n p h
  let F (v : Equiv.Perm (Fin n)) (s : ℕ) := ∏ h ∈ cSet v s, f s h
  let h := (w ⟨n - 1, by omega⟩).val + 1
  have hr' : 0 < r ∧ r < n := ⟨hr, by omega⟩
  have hS : r ∈ S := Finset.mem_Icc.mpr ⟨hr, hrn⟩
  have he : (∏ s ∈ S.erase r, F w s) = ∏ s ∈ S.erase r, F (move r w) s := by
    apply Finset.prod_congr rfl
    intro s hs
    simp only [F, cSet_move_of_ne hw (Finset.mem_erase.mp hs).1]
  have hm : h ∈ cSet w r := last_mem_cSet hw hr' hlast
  have hf : F w r = F (move r w) r * f r h := by
    simp only [F, cSet_move_eq_erase hw hr' hlast]
    exact (Finset.prod_erase_mul (cSet w r) (f r) hm).symm
  change (∏ s ∈ S, F w s) = (∏ s ∈ S, F (move r w) s) * f r h
  rw [← Finset.prod_erase_mul S (F w) hS, ← Finset.prod_erase_mul S (F (move r w)) hS,
    he, hf, mul_assoc]

/-- For a fixed prefix `12⋯r`, the cardinality of `C_r` is the number of sites strictly
after the position of `r+1`. -/
theorem cSet_card_of_fixesPrefix {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (hr : 0 < r ∧ r < n) :
    (cSet w r).card = n - 1 - (w.symm ⟨r, hr.2⟩).val := by
  let t := w.symm ⟨r, hr.2⟩
  let e : Fin n ↪ ℕ := ⟨fun p => (w p).val + 1,
    fun _ _ h => w.injective (Fin.ext (Nat.add_right_cancel h))⟩
  have ht : r ≤ t.val := hw.le_site (i := ⟨r, hr.2⟩) (Nat.le_refl r)
  have hmap : cSet w r = (Finset.Ioi t).map e := by
    ext h
    rw [Finset.mem_map]
    constructor
    · intro hh
      obtain ⟨hlo, hhi⟩ := mem_cSet_bounds w hh
      let i : Fin n := ⟨h - 1, by omega⟩
      have hi : i.val + 1 = h := by dsimp [i]; omega
      rw [← hi, mem_cSet_iff_site_lt hw hr] at hh
      exact ⟨w.symm i, Finset.mem_Ioi.mpr hh.2, by
        change (w (w.symm i)).val + 1 = h
        rw [Equiv.apply_symm_apply, hi]⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' : t < p := Finset.mem_Ioi.mp hp
      change (w p).val + 1 ∈ cSet w r
      rw [mem_cSet_iff_site_lt hw hr, Equiv.symm_apply_apply]
      refine ⟨?_, hp'⟩
      have hge : r ≤ (w p).val := hw.symm.le_site (i := p) (by omega)
      by_contra! hle
      have he : w p = ⟨r, hr.2⟩ := Fin.ext (by dsimp; omega)
      apply ne_of_lt hp'
      simpa only [Equiv.symm_apply_apply] using congrArg w.symm he.symm
  rw [hmap, Finset.card_map, Fin.card_Ioi]

/-- For a word fixing `12⋯r`, `m_r` is the displacement of label `r+1` from its
identity position. -/
theorem moveCount_eq_site_sub {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (hr : 0 < r ∧ r < n) :
    moveCount w r = (w.symm ⟨r, hr.2⟩).val - r := by
  rw [moveCount, ite_eq_right (Nat.ne_of_gt hr.1), cSet_card_of_fixesPrefix hw hr]
  have := (w.symm ⟨r, hr.2⟩).isLt
  omega

/-- The canonical count always obeys the paper's bound. -/
theorem moveCount_le {n : ℕ} (w : Equiv.Perm (Fin n)) (r : ℕ) :
    moveCount w r ≤ n - 1 - r := by
  unfold moveCount
  split <;> omega

/-- The paper's complementary relation between the canonical count and `|C_r(w)|`. -/
theorem cSet_card_eq_sub_moveCount {n r : ℕ} (w : Equiv.Perm (Fin n)) (hr : 0 < r) :
    (cSet w r).card = n - 1 - r - moveCount w r := by
  have hsub : cSet w r ⊆ Finset.Icc (r + 2) n := fun _ hm =>
    Finset.mem_Icc.mpr (mem_cSet_bounds w hm)
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  rw [moveCount, ite_eq_right (Nat.ne_of_gt hr)]
  omega

/-- Counts below the end of a fixed prefix vanish. -/
theorem FixesPrefix.moveCount_eq_zero {n r s : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (hs : 0 < s ∧ s < n) (hsr : s < r) : moveCount w s = 0 := by
  rw [moveCount_eq_site_sub (hw.of_le hsr.le) hs, hw.symm ⟨s, hs.2⟩ hsr]
  exact Nat.sub_self s

/-- A type `r` move leaves every other count unchanged. -/
theorem moveCount_move_of_ne {n r s : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (hsr : s ≠ r) : moveCount (move r w) s = moveCount w s := by
  rw [moveCount, moveCount, cSet_move_of_ne hw hsr]

/-- A legal move of type `r` increments its own count. -/
theorem moveCount_move_self {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (hr : 0 < r ∧ r < n)
    (hlast : (w.symm ⟨r, hr.2⟩).val + 1 < n) : moveCount (move r w) r = moveCount w r + 1 := by
  have hge := hw.le_site (i := ⟨r, hr.2⟩) (Nat.le_refl r)
  rw [moveCount_eq_site_sub hw.move hr, moveCount_eq_site_sub hw hr, site_move_val,
    ite_eq_right (Nat.not_lt_of_ge hge), ite_eq_right (Nat.ne_of_lt hlast)]
  omega

/-- Executing concatenated schedules is the same as executing them in succession. -/
theorem applyMoves_append {n : ℕ} (w : Equiv.Perm (Fin n)) (rs ss : List ℕ) :
    applyMoves w (rs ++ ss) = applyMoves (applyMoves w rs) ss :=
  List.foldl_append

/-- The word after the last move in a schedule. -/
theorem applyMoves_snoc {n : ℕ} (w : Equiv.Perm (Fin n)) (rs : List ℕ) (r : ℕ) :
    applyMoves w (rs ++ [r]) = move r (applyMoves w rs) :=
  applyMoves_append w rs [r]

/-- A block of type `r` moves preserves the prefix `12⋯r` and every other count. -/
theorem applyMoves_replicate_fixesPrefix {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (k : ℕ) :
    FixesPrefix r (applyMoves w (List.replicate k r)) ∧
      ∀ s, s ≠ r → moveCount (applyMoves w (List.replicate k r)) s = moveCount w s := by
  induction k with
  | zero => exact ⟨hw, fun _ _ => rfl⟩
  | succ k ih =>
    rw [List.replicate_succ', applyMoves_snoc]
    exact ⟨ih.1.move, fun s hs => (moveCount_move_of_ne ih.1 hs).trans (ih.2 s hs)⟩

/-- For a block starting with `12⋯(r+1)`, label `r+1` advances by the length of the block
as long as the block is within its bound. -/
theorem applyMoves_replicate_site {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix (r + 1) w) (hr : r < n) (k : ℕ) (hk : k ≤ n - 1 - r) :
    ((applyMoves w (List.replicate k r)).symm ⟨r, hr⟩).val = r + k := by
  induction k with
  | zero => exact congrArg Fin.val (hw.symm ⟨r, hr⟩ (Nat.lt_succ_self r))
  | succ k ih =>
    rw [List.replicate_succ', applyMoves_snoc, site_move_val, ih (by omega)]
    have hn : r + k + 1 < n := by omega
    rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right r k)), ite_eq_right (Nat.ne_of_lt hn)]
    omega

/-- A block of the specified length can be reversed until `r+1` is back in place, without
changing the counts of other types. -/
private theorem exists_before_block_aux {n r : ℕ} (hr : 0 < r ∧ r < n) (k : ℕ)
    (w : Equiv.Perm (Fin n)) (hw : FixesPrefix r w) (hk : (w.symm ⟨r, hr.2⟩).val = r + k) :
    ∃ v : Equiv.Perm (Fin n), FixesPrefix (r + 1) v ∧
      applyMoves v (List.replicate k r) = w ∧
      ∀ s, s ≠ r → moveCount v s = moveCount w s := by
  induction k generalizing w with
  | zero =>
    refine ⟨w, ?_, rfl, fun _ _ => rfl⟩
    intro i hi
    by_cases hil : i.val < r
    · exact hw i hil
    · have hir : i.val = r := by omega
      have he : w.symm ⟨r, hr.2⟩ = i := Fin.ext (hk.trans hir.symm)
      calc
        w i = ⟨r, hr.2⟩ := (w.symm_apply_eq).mp he |>.symm
        _ = i := Fin.ext hir.symm
  | succ k ih =>
    let v := (movePositions n r).symm.trans w
    have hfix : FixesPrefix r v := by
      intro i hi
      have hi' : (movePositions n r).symm i = i := Fin.ext (by
        rw [movePositions_symm_val, ite_eq_left hi])
      change w ((movePositions n r).symm i) = i
      rw [hi', hw i hi]
    have hsite : (v.symm ⟨r, hr.2⟩).val = r + k := by
      change (movePositions n r (w.symm ⟨r, hr.2⟩)).val = r + k
      rw [movePositions_val, hk, ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    have he : move r v = w := by
      apply Equiv.ext
      intro i
      change w ((movePositions n r).symm (movePositions n r i)) = w i
      rw [Equiv.symm_apply_apply]
    obtain ⟨u, huf, huv, huc⟩ := ih v hfix hsite
    refine ⟨u, huf, ?_, ?_⟩
    · rw [List.replicate_succ', applyMoves_snoc, huv, he]
    · intro s hs
      rw [huc s hs, ← he, moveCount_move_of_ne hfix hs]

/-- Undo exactly the canonical number of type `r` moves to restore the next fixed label. -/
theorem exists_before_block {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix r w) (hr : 0 < r ∧ r < n) :
    ∃ v : Equiv.Perm (Fin n), FixesPrefix (r + 1) v ∧
      applyMoves v (List.replicate (moveCount w r) r) = w ∧
      ∀ s, s ≠ r → moveCount v s = moveCount w s := by
  apply exists_before_block_aux hr (moveCount w r) w hw
  rw [moveCount_eq_site_sub hw hr, Nat.add_sub_of_le (hw.le_site (Nat.le_refl r))]

/-- A word that fixes all but possibly its last position is the identity. -/
theorem FixesPrefix.eq_refl {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : FixesPrefix (n - 1) w) :
    w = Equiv.refl _ := by
  apply Equiv.ext
  intro i
  change w i = i
  by_cases hi : i.val < n - 1
  · exact hw i hi
  · have hge := hw.symm.le_site (i := i) (Nat.le_of_not_gt hi)
    change n - 1 ≤ (w i).val at hge
    have hwi := (w i).isLt
    have hii := i.isLt
    exact Fin.ext (by omega)

/-- List the types in `[r, r+k)` in descending order, with the specified counts. -/
private def moveTypesIn (counts : ℕ → ℕ) (r k : ℕ) : List ℕ :=
  (List.range' r k).reverse.flatMap fun s => List.replicate (counts s) s

/-- The smallest type is the last block in a nonempty interval of types. -/
private theorem moveTypesIn_succ (counts : ℕ → ℕ) (r k : ℕ) :
    moveTypesIn counts r (k + 1) =
      moveTypesIn counts (r + 1) k ++ List.replicate (counts r) r := by
  simp [moveTypesIn, List.range'_succ]

/-- Only counts in the indicated interval determine the schedule. -/
private theorem moveTypesIn_congr {f g : ℕ → ℕ} {r k : ℕ}
    (h : ∀ s, r ≤ s → s < r + k → f s = g s) :
    moveTypesIn f r k = moveTypesIn g r k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [moveTypesIn_succ, moveTypesIn_succ, h r (Nat.le_refl r) (by omega),
      ih (fun s hlo hhi => h s (by omega) (by omega))]

/-- `canonicalMoveTypes` is the schedule of the recovered counts. -/
theorem canonicalMoveTypes_eq {n : ℕ} (w : Equiv.Perm (Fin n)) :
    canonicalMoveTypes w = moveTypesFromCounts n (moveCount w) := by
  simp only [canonicalMoveTypes, moveTypesFromCounts, List.range'_eq_map_range,
    ← List.map_reverse, List.flatMap_map, Nat.add_comm 1]

/-- Bounded blocks in an interval produce a word fixing the next prefix, and their sizes are
recovered from its cyclic sets. -/
private theorem counts_decode_interval {n : ℕ} (counts : ℕ → ℕ) (k : ℕ) {r : ℕ}
    (hr : 0 < r) (hspan : r + k = n - 1)
    (hc : ∀ s, r ≤ s → s < r + k → counts s ≤ n - 1 - s) :
    let w := applyMoves (Equiv.refl (Fin n)) (moveTypesIn counts r k)
    FixesPrefix r w ∧ ∀ s, r ≤ s → s < r + k → moveCount w s = counts s := by
  induction k generalizing r with
  | zero => exact ⟨fun _ _ => rfl, fun _ hlo hhi => False.elim ((Nat.not_lt_of_ge hlo) hhi)⟩
  | succ k ih =>
    dsimp only
    rw [moveTypesIn_succ, applyMoves_append]
    let v := applyMoves (Equiv.refl (Fin n)) (moveTypesIn counts (r + 1) k)
    have hv : FixesPrefix (r + 1) v ∧
        ∀ s, r + 1 ≤ s → s < r + 1 + k → moveCount v s = counts s :=
      ih (Nat.succ_pos r) (by omega) (fun s hlo hhi => hc s (by omega) (by omega))
    have hw := applyMoves_replicate_fixesPrefix (hv.1.of_le (Nat.le_succ r)) (counts r)
    refine ⟨hw.1, ?_⟩
    intro s hs hsn
    by_cases hsr : s = r
    · subst s
      have hr' : 0 < r ∧ r < n := ⟨hr, by omega⟩
      rw [moveCount_eq_site_sub hw.1 hr',
        applyMoves_replicate_site hv.1 hr'.2 (counts r) (hc r (Nat.le_refl r) (by omega))]
      omega
    · exact (hw.2 s hsr).trans (hv.2 s (by omega) (by omega))

/-- Decoding the cyclic-set counts in the interval above a fixed prefix recovers the word. -/
private theorem decode_counts_interval {n : ℕ} (k : ℕ) {r : ℕ} (hr : 0 < r)
    (hspan : r + k = n - 1) (w : Equiv.Perm (Fin n)) (hw : FixesPrefix r w) :
    applyMoves (Equiv.refl (Fin n)) (moveTypesIn (moveCount w) r k) = w := by
  induction k generalizing r w with
  | zero =>
    have he : n - 1 ≤ r := by omega
    exact (hw.of_le he).eq_refl.symm
  | succ k ih =>
    obtain ⟨v, hv, he, hcounts⟩ := exists_before_block hw ⟨hr, by omega⟩
    rw [moveTypesIn_succ, applyMoves_append]
    rw [moveTypesIn_congr (f := moveCount w) (g := moveCount v)
      (fun s hs _ => (hcounts s (by omega)).symm)]
    rw [ih (Nat.succ_pos r) (by omega) v hv, he]

/-- The canonical sequence of types replays to the original word when it begins with `1`. -/
theorem applyMoves_canonicalMoveTypes {n : ℕ} (hn : 2 ≤ n) {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix 1 w) : applyMoves (Equiv.refl _) (canonicalMoveTypes w) = w := by
  rw [canonicalMoveTypes_eq]
  exact decode_counts_interval (n - 2) (by decide) (by omega) w hw

/-- A prescribed bounded schedule starts with `1` in its resulting word, and recovering the
counts from the cyclic sets returns the prescribed counts on every allowed type. -/
theorem moveCount_applyMoves_fromCounts {n : ℕ} (hn : 2 ≤ n) (counts : ℕ → ℕ)
    (hc : ∀ r, 1 ≤ r → r ≤ n - 2 → counts r ≤ n - 1 - r) :
    let w := applyMoves (Equiv.refl (Fin n)) (moveTypesFromCounts n counts)
    FixesPrefix 1 w ∧ ∀ r, 1 ≤ r → r ≤ n - 2 → moveCount w r = counts r := by
  have hb := counts_decode_interval (n := n) counts (n - 2) (r := 1) (by decide)
    (by omega) (fun r hlo hhi => hc r hlo (by omega))
  exact ⟨hb.1, fun r hlo hhi => hb.2 r hlo (by omega)⟩

/-- Re-encoding the replay of any bounded schedule returns that very schedule. -/
theorem canonicalMoveTypes_applyMoves_fromCounts {n : ℕ} (hn : 2 ≤ n) (counts : ℕ → ℕ)
    (hc : ∀ r, 1 ≤ r → r ≤ n - 2 → counts r ≤ n - 1 - r) :
    canonicalMoveTypes (applyMoves (Equiv.refl (Fin n)) (moveTypesFromCounts n counts)) =
      moveTypesFromCounts n counts := by
  rw [canonicalMoveTypes_eq]
  exact moveTypesIn_congr fun r hlo hhi =>
    (moveCount_applyMoves_fromCounts hn counts hc).2 r hlo (by omega)

/-- After decoding the prescribed bounded schedule, the cardinality of `C_r` is the
complement of the prescribed count, as in Section 3. -/
theorem cSet_card_applyMoves_fromCounts {n : ℕ} (hn : 2 ≤ n) (counts : ℕ → ℕ)
    (hc : ∀ r, 1 ≤ r → r ≤ n - 2 → counts r ≤ n - 1 - r)
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n - 2) :
    let w := applyMoves (Equiv.refl (Fin n)) (moveTypesFromCounts n counts)
    (cSet w r).card = n - 1 - r - counts r := by
  dsimp only
  rw [cSet_card_eq_sub_moveCount _ hr, (moveCount_applyMoves_fromCounts hn counts hc).2 r hr hrn]

/-- The two inverse laws for the encoding imply that bounded counts yielding the same word
agree on every allowed type. -/
theorem moveTypesFromCounts_injective {n : ℕ} (hn : 2 ≤ n) {f g : ℕ → ℕ}
    (hf : ∀ r, 1 ≤ r → r ≤ n - 2 → f r ≤ n - 1 - r)
    (hg : ∀ r, 1 ≤ r → r ≤ n - 2 → g r ≤ n - 1 - r)
    (he : applyMoves (Equiv.refl (Fin n)) (moveTypesFromCounts n f) =
      applyMoves (Equiv.refl (Fin n)) (moveTypesFromCounts n g)) :
    ∀ r, 1 ≤ r → r ≤ n - 2 → f r = g r := by
  intro r hlo hhi
  rw [← (moveCount_applyMoves_fromCounts hn f hf).2 r hlo hhi, he,
    (moveCount_applyMoves_fromCounts hn g hg).2 r hlo hhi]

/-- A first-letter condition at position zero is equivalent to fixing the first letter. -/
theorem fixesPrefix_one_iff {n : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n)) :
    FixesPrefix 1 w ↔ w ⟨0, hn⟩ = ⟨0, hn⟩ := by
  refine ⟨fun hw => hw _ (Nat.zero_lt_succ 0), ?_⟩
  intro hw i hi
  have e : i = ⟨0, hn⟩ := Fin.ext (by change i.val = 0; omega)
  rw [e, hw]

/-- Recording moves retains their types in order. -/
theorem recordMoves_map_r {n : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n)) (rs : List ℕ) :
    (recordMoves w rs).map Move.r = rs := by
  induction rs generalizing w with
  | nil => rfl
  | cons r rs ih => simp only [recordMoves, dite_eq_left hn, List.map_cons, ih]

/-- The canonical list of type/entry pairs projects to the canonical type schedule. -/
theorem canonicalMoves_map_r {n : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n)) :
    (canonicalMoves w).map Move.r = canonicalMoveTypes w :=
  recordMoves_map_r hn _ _

/-- Executing the types of the recorded canonical moves recovers a word beginning with `1`. -/
theorem applyMoves_canonicalMoves {n : ℕ} (hn : 2 ≤ n) {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix 1 w) :
    applyMoves (Equiv.refl _) ((canonicalMoves w).map Move.r) = w := by
  rw [canonicalMoves_map_r (by omega), applyMoves_canonicalMoveTypes hn hw]

/-- Among words beginning with `1`, the canonical list of type/entry pairs identifies the word. -/
theorem canonicalMoves_eq_iff {n : ℕ} (hn : 2 ≤ n) {v w : Equiv.Perm (Fin n)}
    (hv : FixesPrefix 1 v) (hw : FixesPrefix 1 w) :
    canonicalMoves v = canonicalMoves w ↔ v = w := by
  constructor
  · intro h
    have he := congrArg (fun ms => applyMoves (Equiv.refl (Fin n)) (ms.map Move.r)) h
    rwa [applyMoves_canonicalMoves hn hv, applyMoves_canonicalMoves hn hw] at he
  · exact congrArg canonicalMoves

/-- Recording a concatenation records the second list starting at the word reached by the first. -/
theorem recordMoves_append {n : ℕ} (hn : 0 < n) (w : Equiv.Perm (Fin n)) (rs ss : List ℕ) :
    recordMoves w (rs ++ ss) = recordMoves w rs ++ recordMoves (applyMoves w rs) ss := by
  induction rs generalizing w with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, recordMoves, dite_eq_left hn]
    change _ :: recordMoves (move r w) (rs ++ ss) =
      _ :: (recordMoves (move r w) rs ++ recordMoves (applyMoves (move r w) rs) ss)
    rw [ih]

/-- If all counts below `s` vanish, incrementing count `s` appends exactly one move. -/
private theorem moveTypesIn_inc {f g : ℕ → ℕ} {r k s : ℕ}
    (hlo : r ≤ s) (hhi : s < r + k) (he : f s = g s + 1)
    (hother : ∀ t, t ≠ s → f t = g t) (hz : ∀ t, r ≤ t → t < s → g t = 0) :
    moveTypesIn f r k = moveTypesIn g r k ++ [s] := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    rw [moveTypesIn_succ, moveTypesIn_succ]
    by_cases hs : s = r
    · subst s
      rw [he, moveTypesIn_congr (f := f) (g := g) (fun t ht _ => hother t (by omega)),
        List.replicate_succ', List.append_assoc]
    · have hlt : r < s := by omega
      rw [hother r (Ne.symm hs), hz r (Nat.le_refl r) hlt]
      simpa only [List.replicate_zero, List.append_nil] using
        ih (by omega : r + 1 ≤ s) (by omega) (fun t ht hts => hz t (by omega) hts)

/-- A legal move extends the canonical type schedule by its type. -/
theorem canonicalMoveTypes_move {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hr : 0 < r) (hrn : r ≤ n - 2) (hw : FixesPrefix r w)
    (hlast : (w.symm ⟨r, by omega⟩).val + 1 < n) :
    canonicalMoveTypes (move r w) = canonicalMoveTypes w ++ [r] := by
  rw [canonicalMoveTypes_eq, canonicalMoveTypes_eq]
  exact moveTypesIn_inc (by omega) (by omega) (moveCount_move_self hw ⟨hr, by omega⟩ hlast)
    (fun _ hs => moveCount_move_of_ne hw hs)
    (fun s hs hsr => hw.moveCount_eq_zero ⟨hs, by omega⟩ hsr)

/-- A legal move extends the canonical record by its type and the actual old last label. -/
theorem canonicalMoves_move {n r : ℕ} {w : Equiv.Perm (Fin n)}
    (hr : 0 < r) (hrn : r ≤ n - 2) (hw : FixesPrefix r w)
    (hlast : (w.symm ⟨r, by omega⟩).val + 1 < n) :
    canonicalMoves (move r w) =
      canonicalMoves w ++ [⟨r, w ⟨n - 1, by omega⟩⟩] := by
  rw [canonicalMoves, canonicalMoveTypes_move hr hrn hw hlast,
    recordMoves_append (by omega), applyMoves_canonicalMoveTypes (by omega) (hw.of_le hr)]
  simp only [canonicalMoves, recordMoves, dite_eq_left (show 0 < n by omega)]

/-- The identity word has an empty canonical move list. -/
@[simp] theorem canonicalMoves_refl (n : ℕ) : canonicalMoves (Equiv.refl (Fin n)) = [] := by
  have htypes : canonicalMoveTypes (Equiv.refl (Fin n)) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro s _
    have hz : moveCount (Equiv.refl (Fin n)) (s + 1) = 0 := by
      by_cases hs : s + 1 < n
      · exact FixesPrefix.moveCount_eq_zero (r := n) (fun _ _ => rfl) ⟨by omega, hs⟩ hs
      · rw [moveCount, ite_eq_right (Nat.succ_ne_zero _)]
        omega
    simp [hz]
  rw [canonicalMoves, htypes, recordMoves]

/-- Zero counts for the types below `r` force the corresponding prefix to be fixed. -/
private theorem fixesPrefix_of_zero_counts {n : ℕ} {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix 1 w) (r : ℕ) (hr : 1 ≤ r) (hrn : r ≤ n)
    (hz : ∀ s, 1 ≤ s → s < r → moveCount w s = 0) : FixesPrefix r w := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : r = 0
    · simpa only [h] using hw
    · have hv := ih (by omega) (by omega) (fun s hs hsr => hz s hs (by omega))
      obtain ⟨v, hv', he, _⟩ := exists_before_block hv ⟨by omega, by omega⟩
      rw [hz r (by omega) (by omega)] at he
      change v = w at he
      exact he ▸ hv'

/-- Every nonidentity word beginning with `1` has a legal last move. Its type is the smallest
one with positive canonical count. The predecessor's canonical record extends by this move
via `canonicalMoves_move`. -/
theorem exists_canonical_predecessor {n : ℕ} (hn : 2 ≤ n) {w : Equiv.Perm (Fin n)}
    (hw : FixesPrefix 1 w) (hne : w ≠ Equiv.refl _) :
    ∃ (v : Equiv.Perm (Fin n)) (r : ℕ) (_hr : 0 < r) (hrn : r ≤ n - 2),
      FixesPrefix r v ∧ (v.symm ⟨r, by omega⟩).val + 1 < n ∧ w = move r v := by
  have hex : ∃ s, 1 ≤ s ∧ s ≤ n - 2 ∧ 0 < moveCount w s := by
    by_contra! h
    apply hne
    apply FixesPrefix.eq_refl
    exact fixesPrefix_of_zero_counts hw (n - 1) (by omega) (by omega)
      fun s hs hs' => Nat.eq_zero_of_le_zero (h s hs (by omega))
  let r := Nat.find hex
  have ⟨hr, hrn, hpos⟩ : 1 ≤ r ∧ r ≤ n - 2 ∧ 0 < moveCount w r := Nat.find_spec hex
  have hmin : ∀ s < r, ¬(1 ≤ s ∧ s ≤ n - 2 ∧ 0 < moveCount w s) :=
    (Nat.find_eq_iff hex).mp (Eq.refl r) |>.2
  have hfix : FixesPrefix r w := fixesPrefix_of_zero_counts hw r hr (by omega)
    fun s hs hsr => by by_contra! h; exact hmin s hsr ⟨hs, by omega, by omega⟩
  have hvn : 0 < r ∧ r < n := ⟨hr, by omega⟩
  obtain ⟨u, hu, he, _⟩ := exists_before_block hfix hvn
  cases hc : moveCount w r with
  | zero => exact (Nat.ne_of_gt hpos hc).elim
  | succ k =>
    let v := applyMoves u (List.replicate k r)
    have hv := (applyMoves_replicate_fixesPrefix (hu.of_le (Nat.le_succ r)) k).1
    have hbound := moveCount_le w r
    have hsite : (v.symm ⟨r, hvn.2⟩).val = r + k :=
      applyMoves_replicate_site hu hvn.2 k (by omega)
    have hlast : (v.symm ⟨r, hvn.2⟩).val + 1 < n := by rw [hsite]; omega
    rw [hc, List.replicate_succ', applyMoves_snoc] at he
    exact ⟨v, r, hr, hrn, hv, hlast, he.symm⟩

/-- Induct on a canonical encoding: start at the identity and append one legal move at a time.
The step uses `canonicalMoves_move` and `eta_move` to update the record and rate factor. -/
@[elab_as_elim]
theorem canonicalMoves_induction {n : ℕ} (hn : 2 ≤ n) (P : Equiv.Perm (Fin n) → Prop)
    (hbase : P (Equiv.refl _))
    (hstep : ∀ (v : Equiv.Perm (Fin n)) (r : ℕ) (_hr : 0 < r) (hrn : r ≤ n - 2),
      FixesPrefix r v → (v.symm ⟨r, by omega⟩).val + 1 < n → P v → P (move r v))
    (w : Equiv.Perm (Fin n)) (hw : FixesPrefix 1 w) : P w := by
  by_cases he : w = Equiv.refl _
  · exact he ▸ hbase
  · obtain ⟨v, r, hr, hrn, hv, hlast, hmove⟩ := exists_canonical_predecessor hn hw he
    rw [hmove]
    exact hstep v r hr hrn hv hlast (canonicalMoves_induction hn P hbase hstep v (hv.of_le hr))
termination_by (canonicalMoves w).length
decreasing_by
  rw [hmove, canonicalMoves_move hr hrn hv hlast, List.length_append]
  simp

end TasepSchubert
