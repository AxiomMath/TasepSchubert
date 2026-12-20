/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.Group.Action.Defs
import TasepSchubert.Attr
import Mathlib.Tactic.Group

/-!
# Moving a parameter around a periodic chain

Write `sᵢ` for the semilinear interchange at a bond, including the swap of the parameters.
The local Yang–Baxter and inversion equations become ordinary braid and involution relations.
One trip around a chain with `m + 2` sites is the word `p = r sₘ ⋯ s₀`, with `r` the rotation.
The following computation is the word part of Cantini's scattering-matrix argument, (20)–(23):
`p` commutes with every `sᵢ` away from site zero and with `s₀ p s₀`. Thus uniqueness of a
normalized fixed point for this *one* trip suffices. No resonance or rank hypothesis follows
from the word relations alone.
-/

@[expose] public section

namespace TasepSchubert.Exchange

variable {M : Type*} [Monoid M]

/-- The descending string of `k` consecutive bond operators beginning at bond `l` on the right. -/
def bondString (s : ℕ → M) (l : ℕ) : ℕ → M
  | 0 => 1
  | k + 1 => s (l + k) * bondString s l k

/-- Distant bonds commute with a whole string. -/
private theorem commute_string {s : ℕ → M} {z : M} (l k : ℕ)
    (h : ∀ j, l ≤ j → j < l + k → Commute z (s j)) : Commute z (bondString s l k) := by
  induction k with
  | zero => exact Commute.one_right _
  | succ k ih =>
    exact (h (l + k) (by omega) (by omega)).mul_right (ih fun j hj hk => h j hj (by omega))

/-- Move an adjacent interchange through an entire sweep, decreasing its bond index by one. -/
private theorem string_slide (s : ℕ → M) {m : ℕ}
    (far : ∀ a b, a + 1 < b → b ≤ m → Commute (s a) (s b))
    (braid : ∀ a, a < m → s (a + 1) * s a * s (a + 1) = s a * s (a + 1) * s a)
    {k j : ℕ} (hjk : j < k) (hk : k ≤ m) :
    bondString s 0 (k + 1) * s (j + 1) = s j * bondString s 0 (k + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [bondString, Nat.zero_add]
    by_cases h : j = k
    · subst j
      rw [show bondString s 0 (k + 1) = s k * bondString s 0 k by
        simp only [bondString, Nat.zero_add]]
      have hc := commute_string (s := s) (z := s (k + 1)) 0 k
        (fun i _ hi => (far i (k + 1) (by omega) hk).symm)
      calc
        _ = s (k + 1) * s k * s (k + 1) * bondString s 0 k := by
          simp only [mul_assoc, hc.eq]
        _ = _ := by rw [braid k (by omega)]; simp only [mul_assoc]
    · have h' := ih (by omega) (by omega)
      have hc := far j (k + 1) (by omega) hk
      rw [mul_assoc, h', ← mul_assoc, ← hc.eq, mul_assoc]

/-- Moving the pair of complete shortened strings transports the first bond to the last. -/
private theorem two_strings (s : ℕ → M) {m : ℕ}
    (far : ∀ a b, a + 1 < b → b ≤ m → Commute (s a) (s b))
    (braid : ∀ a, a < m → s (a + 1) * s a * s (a + 1) = s a * s (a + 1) * s a)
    {k : ℕ} (hk : k ≤ m) :
    s k * (bondString s 0 k * bondString s 1 k) = (bondString s 0 k * bondString s 1 k) * s 0 := by
  induction k with
  | zero => simp [bondString]
  | succ k ih =>
    have hc := commute_string (s := s) (z := s (k + 1)) 0 k
      (fun i _ hi => (far i (k + 1) (by omega) hk).symm)
    have step : bondString s 0 (k + 1) * bondString s 1 (k + 1) =
        s k * s (k + 1) * (bondString s 0 k * bondString s 1 k) := by
      simp only [bondString, Nat.zero_add, Nat.one_add, Nat.succ_eq_add_one, mul_assoc]
      rw [← mul_assoc (bondString s 0 k), ← hc.eq, mul_assoc]
    rw [step]
    calc
      _ = (s (k + 1) * s k * s (k + 1)) * (bondString s 0 k * bondString s 1 k) := by
        simp only [mul_assoc]
      _ = _ := by rw [braid k (by omega)]; simp only [mul_assoc, ih (by omega)]

/-- Splitting off the rightmost operator of a string. -/
private theorem string_split (s : ℕ → M) (k : ℕ) :
    bondString s 0 (k + 1) = bondString s 1 k * s 0 := by
  induction k with
  | zero => simp [bondString]
  | succ k ih =>
    change s (0 + (k + 1)) * bondString s 0 (k + 1) = (s (1 + k) * bondString s 1 k) * s 0
    simp only [ih, Nat.zero_add, Nat.one_add, Nat.succ_eq_add_one, mul_assoc]

/-- A rotation past the string starting at `1` lowers all its bond indices by one. -/
private theorem string_rotate (s : ℕ → M) (r : M) {m : ℕ}
    (shift : ∀ j, j < m → s (j + 1) * r = r * s j) {k : ℕ} (hk : k ≤ m) :
    bondString s 1 k * r = r * bondString s 0 k := by
  induction k with
  | zero => simp [bondString]
  | succ k ih =>
    simp only [bondString, Nat.one_add, Nat.zero_add, Nat.succ_eq_add_one, mul_assoc]
    rw [ih (by omega), ← mul_assoc, shift k (by omega), mul_assoc]

/-- For `m + 2` sites the scattering word commutes with each interchange except the first,
and commutes with its conjugate by the first interchange. Only the local braid, distant
commutation, first-bond inversion and rotation relations are used. -/
@[tasep_schubert "lem_exchange_word_commutes"]
theorem scatteringWord_commutes (s : ℕ → M) (r : M) (m : ℕ)
    (far : ∀ a b, a + 1 < b → b ≤ m → Commute (s a) (s b))
    (braid : ∀ a, a < m → s (a + 1) * s a * s (a + 1) = s a * s (a + 1) * s a)
    (inv : s 0 * s 0 = 1) (shift : ∀ j, j < m → s (j + 1) * r = r * s j)
    (wrap : s 0 * (r * r) = (r * r) * s m) :
    let p := r * bondString s 0 (m + 1)
    (∀ j, j < m → Commute p (s (j + 1))) ∧ Commute p (s 0 * p * s 0) := by
  dsimp only
  constructor
  · intro j hj
    change _ * _ = _ * _
    rw [mul_assoc, string_slide s far braid hj le_rfl, ← mul_assoc, ← shift j hj, mul_assoc]
  · let e := bondString s 1 m
    let d := bondString s 0 m
    let p := r * bondString s 0 (m + 1)
    have hp : p * s 0 = r * e := by simp only [p, e, string_split s m, mul_assoc, inv, mul_one]
    have he : e * r = r * d := string_rotate s r shift le_rfl
    have hs : (p * s 0) * (p * s 0) = (r * r) * (d * e) := by
      rw [hp, mul_assoc, ← mul_assoc e r, he]; simp only [mul_assoc]
    have hc : s 0 * ((p * s 0) * (p * s 0)) = ((p * s 0) * (p * s 0)) * s 0 := by
      rw [hs, ← mul_assoc, wrap]
      simp only [mul_assoc, d, e, two_strings s far braid le_rfl]
    change p * (s 0 * p * s 0) = s 0 * p * s 0 * p
    calc
      _ = ((p * s 0) * (p * s 0)) * (s 0 * s 0) := by simp only [inv, mul_one, mul_assoc]
      _ = _ := by rw [← mul_assoc, ← hc]; simp only [mul_assoc, inv, mul_one]

/-- On a space of normalized vectors, a unique fixed point of the scattering word is fixed
by every bond and by rotation. The hypotheses on the word are the two conclusions of
`scatteringWord_commutes`. -/
theorem fixed_of_scatteringWord {X : Type*} [MulAction M X] (s : ℕ → M) (r : M) (m : ℕ)
    (inv : s 0 * s 0 = 1) (x : X) :
    let p := r * bondString s 0 (m + 1)
    (∀ j, j < m → Commute p (s (j + 1))) → Commute p (s 0 * p * s 0) →
    p • x = x → (∀ y : X, p • y = y → y = x) →
      (∀ j ≤ m, s j • x = x) ∧ r • x = x := by
  dsimp only
  let p := r * bondString s 0 (m + 1)
  intro hs hc hx hu
  have fixed (z : M) (hz : Commute p z) : z • x = x := by
    apply hu
    change p • (z • x) = _
    rw [← mul_smul, hz.eq, mul_smul, hx]
  have h0 := congrArg (fun v : X => s 0 • v) (fixed _ hc)
  have h0' : p • (s 0 • x) = s 0 • x := by
    simpa only [← mul_smul, ← mul_assoc, inv, one_mul] using h0
  have hall (j : ℕ) (hj : j ≤ m) : s j • x = x := by
    cases j with
    | zero => exact hu _ h0'
    | succ j => exact fixed _ (hs _ hj)
  refine ⟨hall, ?_⟩
  have hb (k : ℕ) (hk : k ≤ m + 1) : bondString s 0 k • x = x := by
    induction k with
    | zero => simp [bondString]
    | succ k ih => rw [bondString, Nat.zero_add, mul_smul, ih (by omega), hall k (by omega)]
  simpa only [mul_smul, hb (m + 1) le_rfl] using hx

end TasepSchubert.Exchange
