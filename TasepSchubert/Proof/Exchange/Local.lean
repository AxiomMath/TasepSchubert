/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The scalar local scattering relations

A local update either leaves an increasing pair in place or exchanges it. The update is
linear on the weights, so a braid is an identity on the six orders of three distinct labels.
-/

@[expose] public section

namespace TasepSchubert.Exchange

variable {K L : Type*} [Field K] [LinearOrder L]

/-- The weight of keeping an increasing pair in place in reciprocal site coordinates.
Here `a` and `b` are the parameters in the *output* order of the site interchange. -/
def keepWeight (x v a b : K) : K :=
  ((1 - v * a) * (1 + x * b)) / ((1 - v * b) * (1 + x * a))

/-- The complementary weight is the jump probability at the bond. -/
theorem one_sub_keepWeight (x v a b : K) (hx : 1 + x * a ≠ 0) (hv : 1 - v * b ≠ 0) :
    1 - keepWeight x v a b = ((a - b) * (x + v)) / ((1 - v * b) * (1 + x * a)) := by
  have hd := mul_ne_zero hv hx
  apply (eq_div_iff hd).2
  rw [keepWeight, sub_mul, div_mul_cancel₀ _ hd]
  ring

/-- Interchanging the parameters inverts the stay weight. -/
theorem keepWeight_mul_swap (x v a b : K) (hxa : 1 + x * a ≠ 0) (hxb : 1 + x * b ≠ 0)
    (hva : 1 - v * a ≠ 0) (hvb : 1 - v * b ≠ 0) :
    keepWeight x v a b * keepWeight x v b a = 1 := by
  rw [keepWeight, keepWeight, div_mul_div_comm, mul_comm ((1 - v * a) * (1 + x * b))]
  exact div_self (mul_ne_zero (mul_ne_zero hvb hxa) (mul_ne_zero hva hxb))

/-- The two-label update on a function of both labels. -/
def updatePair (x v : L → K) (a b : K) (f : L → L → K) (i j : L) : K :=
  if i < j then keepWeight (x i) (v j) a b * f i j
  else if j < i then f i j + (1 - keepWeight (x j) (v i) a b) * f j i
  else f i j

/-- A pair update at swapped parameters undoes the original update. -/
theorem updatePair_inverse (x v : L → K) (a b : K) (f : L → L → K) (i j : L)
    (hx : ∀ l, 1 + x l * a ≠ 0 ∧ 1 + x l * b ≠ 0)
    (hv : ∀ l, 1 - v l * a ≠ 0 ∧ 1 - v l * b ≠ 0) :
    updatePair x v a b (updatePair x v b a f) i j = f i j := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp only [updatePair, ite_eq_left h, ← mul_assoc,
      keepWeight_mul_swap _ _ _ _ (hx i).1 (hx i).2 (hv j).1 (hv j).2, one_mul]
  · simp only [updatePair, lt_irrefl, ite_false]
  · simp only [updatePair, ite_eq_left h, ite_eq_right h.not_gt]
    linear_combination (-f j i) *
      keepWeight_mul_swap (x j) (v i) a b (hx j).1 (hx j).2 (hv i).1 (hv i).2

/-- Update the first two labels of a triple. -/
def updateLeft (x v : L → K) (a b : K) (f : L → L → L → K) (i j k : L) : K :=
  updatePair x v a b (fun i j => f i j k) i j

/-- Update the last two labels of a triple. -/
def updateRight (x v : L → K) (a b : K) (f : L → L → L → K) (i j k : L) : K :=
  updatePair x v a b (f i) j k

set_option maxHeartbeats 950000 in
-- The six rational identities expand to polynomials in the label and site variables.
/-- The two strings of three updates agree on all six orders of an increasing triple. -/
private theorem braid_sorted (x v : L → K) (a b c : K) (f : L → L → L → K)
    (i j k : L) (hij : i < j) (hjk : j < k)
    (hx : ∀ l, 1 + x l * a ≠ 0 ∧ 1 + x l * b ≠ 0 ∧ 1 + x l * c ≠ 0)
    (hv : ∀ l, 1 - v l * a ≠ 0 ∧ 1 - v l * b ≠ 0 ∧ 1 - v l * c ≠ 0) :
    let p := updateRight x v b c (updateLeft x v a c (updateRight x v a b f))
    let q := updateLeft x v a b (updateRight x v a c (updateLeft x v b c f))
    p i j k = q i j k ∧ p i k j = q i k j ∧ p j i k = q j i k ∧
      p j k i = q j k i ∧ p k i j = q k i j ∧ p k j i = q k j i := by
  have hik := hij.trans hjk
  have hnij := hij.not_gt
  have hnjk := hjk.not_gt
  have hnik := hik.not_gt
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [updateRight, updateLeft, updatePair, hij, hjk, hik, hnij, hnjk, hnik,
      ite_true, ite_false, keepWeight] <;>
    field_simp (discharger := first | assumption | solve
      | simpa only [mul_comm] using (hx i).1
      | simpa only [mul_comm] using (hx i).2.1
      | simpa only [mul_comm] using (hx i).2.2
      | simpa only [mul_comm] using (hx j).1
      | simpa only [mul_comm] using (hx j).2.1
      | simpa only [mul_comm] using (hx j).2.2
      | simpa only [mul_comm] using (hv j).1
      | simpa only [mul_comm] using (hv j).2.1
      | simpa only [mul_comm] using (hv j).2.2
      | simpa only [mul_comm] using (hv k).1
      | simpa only [mul_comm] using (hv k).2.1
      | simpa only [mul_comm] using (hv k).2.2) <;> ring

/-- The local Yang–Baxter relation in reciprocal coordinates, for three distinct labels. -/
theorem update_braid (x v : L → K) (a b c : K) (f : L → L → L → K)
    (i j k : L) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hx : ∀ l, 1 + x l * a ≠ 0 ∧ 1 + x l * b ≠ 0 ∧ 1 + x l * c ≠ 0)
    (hv : ∀ l, 1 - v l * a ≠ 0 ∧ 1 - v l * b ≠ 0 ∧ 1 - v l * c ≠ 0) :
    updateRight x v b c (updateLeft x v a c (updateRight x v a b f)) i j k =
      updateLeft x v a b (updateRight x v a c (updateLeft x v b c f)) i j k := by
  rcases lt_or_gt_of_ne hij with h₁ | h₁
  · rcases lt_or_gt_of_ne hjk with h₂ | h₂
    · exact (braid_sorted x v a b c f i j k h₁ h₂ hx hv).1
    · rcases lt_or_gt_of_ne hik with h₃ | h₃
      · exact (braid_sorted x v a b c f i k j h₃ h₂ hx hv).2.1
      · exact (braid_sorted x v a b c f k i j h₃ h₁ hx hv).2.2.2.1
  · rcases lt_or_gt_of_ne hik with h₃ | h₃
    · exact (braid_sorted x v a b c f j i k h₁ h₃ hx hv).2.2.1
    · rcases lt_or_gt_of_ne hjk with h₂ | h₂
      · exact (braid_sorted x v a b c f j k i h₂ h₃ hx hv).2.2.2.2.1
      · exact (braid_sorted x v a b c f k j i h₂ h₁ hx hv).2.2.2.2.2

end TasepSchubert.Exchange
