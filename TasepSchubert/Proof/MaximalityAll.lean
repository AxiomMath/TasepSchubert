/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Inputs
public import TasepSchubert.Defs.Schubert
public import TasepSchubert.Definitions
import TasepSchubert.Proof.Maximality
import TasepSchubert.Proof.SpectralFormula
import TasepSchubert.Proof.StationaryProperties
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Filter
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Maximality of the rate product for all words

A cyclic shift places label `1` first without changing the stationary weight or the cyclic
sets defining the rate product. The coefficient formula then gives a polynomial quotient,
whose maximality follows from the Kim–Williams one-alphabet result.
-/

namespace TasepSchubert

/-- Advancing every site by one preserves cyclic order. -/
private theorem cyclicBetween_finRotate {n : ℕ} (a b c : Fin n) :
    cyclicBetween (finRotate n a) (finRotate n b) (finRotate n c) ↔ cyclicBetween a b c := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hlast (i : Fin (n + 1)) : i = Fin.last n ↔ i.val = n :=
      ⟨congrArg Fin.val, fun h => Fin.ext h⟩
    simp only [cyclicBetween, Fin.lt_def, coe_finRotate, hlast]
    repeat' first | omega | split

/-- The cyclic sets do not change when the word is read one site later. -/
private theorem cSet_shift_one {n : ℕ} (w : Equiv.Perm (Fin n)) (r : ℕ) :
    cSet ((finRotate n).trans w) r = cSet w r := by
  by_cases hr : 0 < r ∧ r < n
  · simp only [cSet, dite_eq_left hr, Equiv.symm_trans_apply]
    congr 1
    apply Finset.filter_congr
    intro h _
    refine and_congr_right fun _ => ?_
    have e := cyclicBetween_finRotate
      ((finRotate n).symm (w.symm ⟨r, hr.2⟩))
      ((finRotate n).symm (w.symm h))
      ((finRotate n).symm (w.symm ⟨r - 1, by omega⟩))
    simpa only [Equiv.apply_symm_apply] using e.symm
  · simp [cSet, hr]

/-- The canonical rate product is unchanged by one left shift. -/
private theorem eta_shift_one {n : ℕ} (w : Equiv.Perm (Fin n)) :
    eta (w * finRotate n) = eta w := by
  simp only [Equiv.Perm.mul_def, eta, cSet_shift_one]

/-- The canonical rate product is unchanged by any cyclic shift. -/
private theorem eta_cyclic_shift {n : ℕ} (w : Equiv.Perm (Fin n)) (k : ℕ) :
    eta ((finRotate n ^ k).trans w) = eta w := by
  change eta (w * finRotate n ^ k) = eta w
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, eta_shift_one, ih]

/-- The maximality assertion of Theorem 2.1 for every word, conditional on the cited spectral
extension and one-alphabet monomial maximality. -/
@[tasep_schubert "prop_general_rate_maximality"]
public theorem maximality_all_words (hex : CantiniExchange) (hkw : KimWilliamsMonomial)
    {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ) :
    ∀ w, ∃ F : WeightPoly, ψ w = eta w * F ∧
      ∀ a ∈ schubertRatePairs n, ¬jumpRate a.1 a.2 ∣ F := by
  intro w
  obtain ⟨G, hG⟩ := hex hn ψ hψ
  let _ : NeZero n := ⟨by omega⟩
  let z : Fin n := ⟨0, by omega⟩
  let i := w.symm z
  let v := (finRotate n ^ i.val).trans w
  have hz : (0 : Fin n) = z := Fin.ext (by simp [z])
  have hi : (finRotate n ^ i.val) z = i := by
    rw [← hz, Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate (k := i),
      finCycle_apply, zero_add]
  have hv : v z = z := (congrArg w hi).trans (w.apply_symm_apply z)
  obtain ⟨F, hF, _⟩ := prop_formula_of_exchange hex hn ψ hψ v hv
  have heq : ψ w = eta w * F := by
    simpa only [v, hG.steady_cyclic_shift, eta_cyclic_shift] using hF
  refine ⟨F, heq, ?_⟩
  rintro ⟨p, k⟩ ha
  obtain ⟨hp, hk, hpk⟩ := mem_schubertRatePairs.mp ha
  exact no_rate_dvd_quotient hkw hn ψ hψ w F heq hp hk hpk

end TasepSchubert
