/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Exchange.Circuit
public import TasepSchubert.Proof.Exchange.SweepMatrix
import TasepSchubert.Attr
import TasepSchubert.Proof.Exchange.StationaryUnique
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Specialization of the scattering matrix

At `x_p = -p`, `v_h = h`, with just `t₀ = -1` and all other site parameters zero, the
linear sweep consists of positive-rate jumps and positive skips. Its entries are regular
at this point, which lets one transfer nonzero determinants back to the rational functions.
-/

public section

open MvPolynomial
open scoped Matrix BigOperators

namespace TasepSchubert.Exchange

variable {m : ℕ}

/-- The states of a circuit with `m + 2` sites. -/
abbrev State (m : ℕ) := Equiv.Perm (Fin (m + 2))

/-- Rotate a source state one step clockwise. -/
private def turn (m : ℕ) : Equiv.Perm (State m) := Equiv.mulRight (finRotate (m + 2)).symm

/-- The transposition of the state at step `k` of the open sweep. -/
private def sweepSwap (m k : ℕ) : Equiv.Perm (State m) :=
  swapEquiv (cyclicSite m k) (cyclicSite m (k + 1))

/-- Sweep with the given jump fractions, followed by rotation of the states. -/
private def withTurn {A : Type*} [CommRing A] (a : ℕ → State m → A) :
    Matrix (State m) (State m) A :=
  jumpMatrix (turn m) 1 * sweepMatrix (sweepSwap m) a (m + 1)

/-- The jump fractions in the rational scattering circuit. -/
private noncomputable def rationalJump (m k : ℕ) : State m → SiteFraction (m + 2) :=
  jumpWeight labelX labelV (siteT (cyclicSite m (k + 1))) (siteT (cyclicSite m 0))
    (cyclicSite m k) (cyclicSite m (k + 1))

/-- The rational matrix of one trip around the circuit. -/
noncomputable def scatteringMatrix (m : ℕ) : Matrix (State m) (State m) (SiteFraction (m + 2)) :=
  withTurn (rationalJump m)

/-- The shift of the site parameters after the circuit has canceled, so the operator
acts by ordinary multiplication by the rational scattering matrix. -/
theorem scatteringOp_mulVec (F : SpectralVector (m + 2)) :
    scatteringOp m F = scatteringMatrix m *ᵥ F := by
  have h (k : ℕ) : linearSweep (fun k => cyclicSite m (k + 1)) (cyclicSite m 0) k F =
      sweepMatrix (sweepSwap m) (rationalJump m) k *ᵥ F := by
    induction k with
    | zero => simp [linearSweep, sweepMatrix]; rfl
    | succ k ih =>
      change localOp _ _ _ _ (linearSweep _ _ k F) = _
      rw [ih, sweepMatrix, ← Matrix.mulVec_mulVec, localOp, bondUpdate_eq_mulVec]
      rfl
  rw [scatteringOp_eq_linearSweep]
  change stateOp _ (linearSweep _ _ _ F) = _
  rw [h]
  funext w
  rw [scatteringMatrix, withTurn, ← Matrix.mulVec_mulVec, jumpMatrix_mulVec]
  change _ = (1 - 1) * _ + 1 * (sweepMatrix (sweepSwap m) (rationalJump m) (m + 1) *ᵥ F)
    ((finRotate (m + 2)).trans w)
  simp only [sub_self, zero_mul, one_mul, zero_add]
  rfl

/-- A scattering matrix preserves mass. -/
theorem scatteringMatrix_colSum (w : State m) : ∑ u, scatteringMatrix m u w = 1 :=
  mul_colSum _ _ (jumpMatrix_colSum _ _) (sweepMatrix_colSum _ _ _) w

/-- Specialization of the species parameters that realizes the label-gap jump rate. -/
private noncomputable def evalWeight (m : ℕ) : WeightPoly →+* ℚ :=
  eval₂Hom (Int.castRingHom ℚ) (Sum.elim (fun p => -(p : ℚ)) (fun h => (m + 2 : ℕ) + 1 - h))

/-- Keep just the distinguished site parameter, with value `-1`. -/
private def evalSite (m : ℕ) (i : Fin (m + 2)) : ℚ := if i = cyclicSite m 0 then -1 else 0

/-- Evaluate both species and site parameters. -/
private noncomputable def evalCircuit (m : ℕ) : SitePoly (m + 2) →+* ℚ :=
  eval₂Hom (evalWeight m) (evalSite m)

/-- The first species alphabet evaluates to minus the one-based label. -/
private theorem evalCircuit_x (l : Fin (m + 2)) :
    evalCircuit m (C (xVar (l.val + 1))) = -((l.val : ℚ) + 1) := by
  simp [evalCircuit, evalWeight, xVar]

/-- The second species alphabet evaluates to the one-based label. -/
private theorem evalCircuit_v (l : Fin (m + 2)) :
    evalCircuit m (C (vVar (m + 2) (l.val + 1))) = (l.val : ℚ) + 1 := by
  simp only [evalCircuit, evalWeight, vVar, uVar, eval₂Hom_C, eval₂Hom_X', Sum.elim_inr]
  have hidx : m + 2 + 1 - (l.val + 1) = m + 2 - l.val := by omega
  rw [hidx, Nat.cast_sub l.isLt.le]
  push_cast
  ring

/-- The common denominator of a rational stay fraction, in polynomial coordinates. -/
private noncomputable def stepDenom (l h a b : Fin (m + 2)) : SitePoly (m + 2) :=
  (1 - C (vVar (m + 2) (h.val + 1)) * X b) * (1 + C (xVar (l.val + 1)) * X a)

/-- Every stay denominator is positive at the specialization. -/
private theorem evalCircuit_stepDenom_pos (l h a b : Fin (m + 2)) :
    0 < evalCircuit m (stepDenom l h a b) := by
  have hl : (0 : ℚ) ≤ l.val := Nat.cast_nonneg _
  have hh : (0 : ℚ) ≤ h.val := Nat.cast_nonneg _
  simp only [stepDenom, map_mul, map_add, map_sub, map_one, evalCircuit_x, evalCircuit_v,
    show ∀ i, evalCircuit m (X i) = evalSite m i from fun i => eval₂Hom_X' _ _ _]
  apply mul_pos <;> simp only [evalSite] <;> split <;> linarith

/-- Invert exactly the denominators that do not vanish at the specialization. -/
private noncomputable def regular (m : ℕ) : Submonoid (SitePoly (m + 2)) :=
  (nonZeroDivisors ℚ).comap (evalCircuit m).toMonoidHom

/-- A ring on which both the generic and the specialized matrix are defined. -/
private abbrev RegularRing (m : ℕ) := Localization (regular m)

/-- The stay fraction, regarded as an element regular at the specialized point. -/
private noncomputable def regularKeep (l h a b : Fin (m + 2)) : RegularRing m :=
  IsLocalization.mk' (M := regular m) _ (stepDenom l h b a) ⟨stepDenom l h a b,
    show evalCircuit m (stepDenom l h a b) ∈ nonZeroDivisors ℚ from
      mem_nonZeroDivisors_iff_ne_zero.mpr (evalCircuit_stepDenom_pos l h a b).ne'⟩

/-- The lift of the specialization to the ring of regular rational functions. -/
private noncomputable def specialize (m : ℕ) : RegularRing m →+* ℚ :=
  IsLocalization.lift fun t : regular m => isUnit_iff_ne_zero.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp t.property)

/-- The map into the full site fraction field. -/
private noncomputable def toGeneric (m : ℕ) : RegularRing m →+* SiteFraction (m + 2) :=
  IsLocalization.lift fun t : regular m => isUnit_iff_ne_zero.mpr (fun hz =>
    (mem_nonZeroDivisors_iff_ne_zero.mp t.property) (by
      have he := IsFractionRing.injective (SitePoly (m + 2)) (SiteFraction (m + 2))
        (hz.trans (map_zero (algebraMap (SitePoly (m + 2)) (SiteFraction (m + 2)))).symm)
      exact (congrArg (evalCircuit m) he).trans (map_zero _)))

/-- A regular stay fraction maps to the corresponding quotient under either field map. -/
private theorem lift_regularKeep {K : Type*} [Field K] (g : SitePoly (m + 2) →+* K)
    (hg : ∀ t : regular m, IsUnit (g t)) (l h a b : Fin (m + 2)) :
    (IsLocalization.lift hg : RegularRing m →+* K) (regularKeep l h a b) =
      g (stepDenom l h b a) / g (stepDenom l h a b) := by
  let y : regular m := ⟨stepDenom l h a b,
    show evalCircuit m (stepDenom l h a b) ∈ nonZeroDivisors ℚ from
      mem_nonZeroDivisors_iff_ne_zero.mpr (evalCircuit_stepDenom_pos l h a b).ne'⟩
  let G : RegularRing m →+* K := IsLocalization.lift hg
  change G (IsLocalization.mk' _ _ y) = _
  apply (eq_div_iff (hg y).ne_zero).mpr
  have he := congrArg G (IsLocalization.mk'_spec (RegularRing m) (stepDenom l h b a) y)
  simpa only [map_mul, show ∀ p, G (algebraMap _ _ p) = g p from IsLocalization.lift_eq hg]
    using he

/-- The jump fractions of the whole circuit lie in the regular ring. -/
private noncomputable def regularJump (m k : ℕ) (w : State m) : RegularRing m :=
  let i := cyclicSite m k
  let j := cyclicSite m (k + 1)
  if w i < w j then 1 - regularKeep (w i) (w j) j (cyclicSite m 0) else 0

/-- The quotient expression of the generic stay weight. -/
private theorem toGeneric_regularKeep (l h a b : Fin (m + 2)) :
    toGeneric m (regularKeep l h a b) = keepWeight (labelX l) (labelV h) (siteT a) (siteT b) := by
  unfold toGeneric
  rw [lift_regularKeep]
  simp only [stepDenom, keepWeight, labelX, labelV, siteT, map_mul, map_add, map_sub, map_one]

/-- The regular matrix maps to the original scattering matrix. -/
private theorem toGeneric_withTurn :
    (toGeneric m).mapMatrix (withTurn (regularJump m)) = scatteringMatrix m := by
  rw [withTurn, map_mul, map_jumpMatrix, map_sweepMatrix, scatteringMatrix, withTurn]
  congr 1
  · congr 1
    funext w
    exact map_one _
  · congr 1
    funext k w
    simp only [Function.comp_apply, regularJump, rationalJump, jumpWeight, apply_ite (toGeneric m),
      map_sub, map_one, map_zero, toGeneric_regularKeep]

/-- The specialized jump fractions. -/
private noncomputable def positiveJump (m k : ℕ) (w : State m) : ℚ :=
  specialize m (regularJump m k w)

/-- The rational matrix of the specialized circuit. -/
private noncomputable def positiveMatrix (m : ℕ) : Matrix (State m) (State m) ℚ :=
  withTurn (positiveJump m)

/-- The regular matrix maps to the specialized matrix. -/
private theorem specialize_withTurn :
    (specialize m).mapMatrix (withTurn (regularJump m)) = positiveMatrix m := by
  rw [withTurn, map_mul, map_jumpMatrix, map_sweepMatrix, positiveMatrix, withTurn]
  congr 1
  congr 1
  funext w
  exact map_one _

/-- At a nonwrapping physical bond the transported right parameter is `-1`, while
the left parameter is zero. The jump fraction is the positive label gap over `h + 1`. -/
private theorem positiveJump_formula {k : ℕ} (hk : k < m + 1) (w : State m) :
    let l := w (cyclicSite m k)
    let h := w (cyclicSite m (k + 1))
    positiveJump m k w = if l < h then ((h.val : ℚ) - l.val) / ((h.val : ℚ) + 2) else 0 := by
  dsimp only
  unfold positiveJump regularJump
  rw [apply_ite (specialize m), map_sub, map_one, map_zero]
  split
  · have hne : cyclicSite m (k + 1) ≠ cyclicSite m 0 := by
      intro h
      have hl := congrArg Fin.val h
      rw [cyclicSite_val (by omega), cyclicSite_val (by omega)] at hl
      omega
    unfold specialize
    rw [lift_regularKeep]
    simp only [stepDenom, map_mul, map_sub, map_add, map_one, evalCircuit_x, evalCircuit_v,
      show ∀ i, evalCircuit m (X i) = evalSite m i from fun i => eval₂Hom_X' _ _ _,
      evalSite, hne, ite_false, ite_true, mul_zero, sub_zero, add_zero, one_mul, mul_one,
      mul_neg, sub_neg_eq_add, neg_neg]
    have hd : (1 : ℚ) + ((w (cyclicSite m (k + 1))).val + 1) ≠ 0 := by positivity
    rw [show ((w (cyclicSite m (k + 1))).val : ℚ) + 2 =
      1 + ((w (cyclicSite m (k + 1))).val + 1) by ring]
    apply (eq_div_iff hd).2
    rw [sub_mul, div_mul_cancel₀ _ hd]
    ring
  · rfl

/-- Every step at the specialization can be skipped, and every increasing pair can jump. -/
private theorem positiveJump_bounds {k : ℕ} (hk : k < m + 1) (w : State m) :
    0 ≤ positiveJump m k w ∧ positiveJump m k w < 1 := by
  rw [positiveJump_formula hk]
  split_ifs with h
  · have hh : (0 : ℚ) ≤ (w (cyclicSite m (k + 1))).val := Nat.cast_nonneg _
    have hl : (0 : ℚ) ≤ (w (cyclicSite m k)).val := Nat.cast_nonneg _
    have hd : 0 < ((w (cyclicSite m (k + 1))).val : ℚ) + 2 := by linarith
    refine ⟨div_nonneg (sub_nonneg.mpr ?_) hd.le, (div_lt_one hd).mpr ?_⟩
    · exact_mod_cast h.le
    · linarith
  · exact ⟨le_rfl, zero_lt_one⟩

/-- A jump of an increasing pair has strictly positive weight. -/
private theorem positiveJump_pos {k : ℕ} (hk : k < m + 1) (w : State m)
    (h : w (cyclicSite m k) < w (cyclicSite m (k + 1))) : 0 < positiveJump m k w := by
  rw [positiveJump_formula hk, ite_eq_left h]
  apply div_pos (sub_pos.mpr (by exact_mod_cast h))
  positivity

/-- The specialized matrix is nonnegative. -/
private theorem positiveMatrix_nonneg (i j : State m) : 0 ≤ positiveMatrix m i j := by
  rw [positiveMatrix, withTurn, jumpMatrix_one_mul]
  exact sweepMatrix_nonneg _ _ _ (fun _ hk w =>
    ⟨(positiveJump_bounds hk w).1, (positiveJump_bounds hk w).2.le⟩) _ _

/-- Skipping all jumps in a sweep rotates the source state. -/
private theorem positiveMatrix_skip (w : State m) : 0 < positiveMatrix m (turn m w) w := by
  rw [positiveMatrix, withTurn, jumpMatrix_one_mul, Equiv.symm_apply_apply]
  exact (sweepMatrix_pos _ _ _ (fun _ hk => positiveJump_bounds hk) _).1

/-- A single legal jump at any bond of the open sweep can be followed by rotation. -/
private theorem positiveMatrix_take {k : ℕ} (hk : k < m + 1) (w : State m)
    (h : w (cyclicSite m k) < w (cyclicSite m (k + 1))) :
    0 < positiveMatrix m (turn m (sweepSwap m k w)) w := by
  rw [positiveMatrix, withTurn, jumpMatrix_one_mul, Equiv.symm_apply_apply]
  exact (sweepMatrix_pos _ _ _ (fun _ hk => positiveJump_bounds hk) _).2 _ hk
    (positiveJump_pos hk w h)

/-- All powers of a nonnegative matrix are nonnegative. -/
private theorem pow_nonneg (k : ℕ) (i j : State m) : 0 ≤ (positiveMatrix m ^ k) i j := by
  induction k generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> simp
  | succ k ih => rw [pow_succ]; exact mul_entry_nonneg ih positiveMatrix_nonneg i j

/-- Skipping jumps in `k` sweeps rotates a state `k` times. -/
private theorem positiveMatrix_pow_skip (k : ℕ) (w : State m) :
    0 < (positiveMatrix m ^ k) ((turn m ^ k) w) w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Equiv.Perm.mul_apply]
    exact mul_entry_pos (pow_nonneg k) positiveMatrix_nonneg (ih (turn m w)) (positiveMatrix_skip w)

/-- The `n`-fold rotation is the identity on states. -/
private theorem turn_pow (m : ℕ) : turn m ^ (m + 2) = 1 := by
  let R := finRotate (m + 2)
  have hsite (k i : ℕ) : (R ^ k) (cyclicSite m i) = cyclicSite m (i + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_cyclicSite, Nat.add_assoc]
  have hR : R ^ (m + 2) = 1 := by
    ext i : 1
    conv_lhs => rw [← cyclicSite_val_index i, hsite]
    apply Fin.ext
    change (i.val + (m + 2)) % (m + 2) = i.val
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hs (k : ℕ) : turn m ^ k = Equiv.mulRight ((R ^ k)⁻¹) := by
    induction k with
    | zero => ext w : 1; simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ, mul_inv_rev]
      ext w : 1
      change w * R⁻¹ * (R ^ k)⁻¹ = w * (R⁻¹ * (R ^ k)⁻¹)
      rw [mul_assoc]
  rw [hs, hR]
  ext w : 1
  simp

/-- Rotating a swapped state transports its two swap sites. -/
private theorem turn_swapWord (i j : Fin (m + 2)) (w : State m) :
    turn m (swapWord i j w) = swapWord (finRotate _ i) (finRotate _ j) (turn m w) := by
  let R := finRotate (m + 2)
  change R.symm.trans ((Equiv.swap i j).trans w) =
    (Equiv.swap (R i) (R j)).trans (R.symm.trans w)
  have he := congrArg (fun e : State m => e.trans R.symm) (R.symm_trans_swap_trans i j)
  rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl] at he
  rw [← Equiv.trans_assoc, he, Equiv.trans_assoc]

/-- A full period of the specialized sweep has a positive entry for each legal ring jump.
For the wrapping bond, first skip all jumps for one sweep so that it becomes the first bond. -/
private theorem positiveMatrix_pow_jump {w v : State m} (h : Jump w v) :
    0 < (positiveMatrix m ^ (m + 2)) v w := by
  obtain ⟨i, hi, rfl⟩ := h
  let P := positiveMatrix m
  let v := swapAdjacent w i
  have hfinish : (turn m ^ (m + 1)) (turn m v) = v := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ, turn_pow, Equiv.Perm.one_apply]
  by_cases hk : i.val < m + 1
  · have hv : v = sweepSwap m i.val w := by
      simp only [v, sweepSwap, swapEquiv_apply, swapWord, swapAdjacent, cyclicSite_val_index,
        ← nextSite_cyclicSite i.val]
    have hi' : w (cyclicSite m i.val) < w (cyclicSite m (i.val + 1)) := by
      rw [← nextSite_cyclicSite, cyclicSite_val_index]
      exact hi
    have h₁ := positiveMatrix_take hk w hi'
    rw [← hv] at h₁
    have h₂ := positiveMatrix_pow_skip (m + 1) (turn m v)
    rw [hfinish] at h₂
    change 0 < (P ^ (m + 1 + 1)) v w
    rw [pow_succ]
    exact mul_entry_pos (pow_nonneg (m + 1)) positiveMatrix_nonneg h₂ h₁
  · have hl : i = cyclicSite m (m + 1) := Fin.ext (by
      rw [cyclicSite_val (by omega)]
      have h := i.isLt
      omega)
    have hn : nextSite i = cyclicSite m 0 := by rw [hl, nextSite_cyclicSite, cyclicSite_wrap]
    have hRi : finRotate (m + 2) i = cyclicSite m 0 := by
      rw [hl, finRotate_cyclicSite, cyclicSite_wrap]
    have hRj : finRotate (m + 2) (nextSite i) = cyclicSite m 1 := by
      rw [hn, finRotate_cyclicSite]
    have hv : turn m v = sweepSwap m 0 (turn m w) := by
      change turn m (swapWord i (nextSite i) w) = _
      rw [turn_swapWord, hRi, hRj, sweepSwap, swapEquiv_apply]
    have hi' : turn m w (cyclicSite m 0) < turn m w (cyclicSite m 1) := by
      rw [← hRi, ← hRj]
      change w ((finRotate (m + 2)).symm (finRotate (m + 2) i)) <
        w ((finRotate (m + 2)).symm (finRotate (m + 2) (nextSite i)))
      simpa only [Equiv.symm_apply_apply] using hi
    have h₁ := positiveMatrix_take (by omega : 0 < m + 1) (turn m w) hi'
    rw [← hv] at h₁
    have h₂ : 0 < (P ^ 2) (turn m (turn m v)) w := by
      rw [pow_two]
      exact mul_entry_pos positiveMatrix_nonneg positiveMatrix_nonneg h₁ (positiveMatrix_skip w)
    have h₃ := positiveMatrix_pow_skip m (turn m (turn m v))
    have hh : (turn m ^ m) (turn m (turn m v)) = v := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ, ← Equiv.Perm.mul_apply, ← pow_succ, turn_pow,
        Equiv.Perm.one_apply]
    rw [hh] at h₃
    change 0 < (P ^ (m + 2)) v w
    rw [pow_add]
    exact mul_entry_pos (pow_nonneg m) (pow_nonneg 2) h₃ h₂

/-- All states can reach the identity by positive transitions of the period matrix. -/
private theorem positiveMatrix_reaches (w : State m) :
    Relation.ReflTransGen (fun u v => 0 < (positiveMatrix m ^ (m + 2)) v u) w (Equiv.refl _) := by
  have transport (v : State m) (hr : Relation.ReflTransGen Jump w v) :
      Relation.ReflTransGen (fun u v => 0 < (positiveMatrix m ^ (m + 2)) v u) w v := by
    induction hr with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact ih.tail (positiveMatrix_pow_jump h)
  exact transport _ (jump_reaches w _)

/-- The specialized period matrix has column sums one. -/
private theorem positiveMatrix_pow_colSum (k : ℕ) (w : State m) :
    ∑ i, (positiveMatrix m ^ k) i w = 1 := by
  induction k generalizing w with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ]
    exact mul_colSum _ _ ih (mul_colSum _ _ (jumpMatrix_colSum _ _) (sweepMatrix_colSum _ _ _)) w

/-- Normalizing a fixed-vector matrix commutes with specialization of the entries. -/
private theorem map_fixedMatrix {A B J : Type*} [CommRing A] [CommRing B] [Fintype J]
    [DecidableEq J] (g : A →+* B) (M : Matrix J J A) (o : J) (a : J → A) :
    g.mapMatrix (fixedMatrix M o a) = fixedMatrix (g.mapMatrix M) o (g ∘ a) := by
  ext i j : 1
  simp only [fixedMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
    Matrix.one_apply, apply_ite g, map_sub, map_one, map_zero, Function.comp_apply]

/-- The map from regular rational functions to the full fraction field is injective. -/
private theorem toGeneric_injective : Function.Injective (toGeneric m) := by
  unfold toGeneric
  rw [IsLocalization.lift_injective_iff]
  intro x y
  refine ⟨fun h => ?_, fun h => congrArg _ (IsFractionRing.injective (SitePoly (m + 2))
    (SiteFraction (m + 2)) h)⟩
  have h' := congrArg (toGeneric m) h
  unfold toGeneric at h'
  simpa only [IsLocalization.lift_eq] using h'

/-- Nonvanishing of a determinant at the specialization proves its generic nonvanishing. -/
private theorem det_ne_zero_of_specialization (M : Matrix (State m) (State m) (RegularRing m))
    (h : ((specialize m).mapMatrix M).det ≠ 0) : ((toGeneric m).mapMatrix M).det ≠ 0 := by
  rw [← RingHom.map_det] at h ⊢
  intro hz
  apply h
  have hM := toGeneric_injective (hz.trans (map_zero (toGeneric m)).symm)
  rw [hM, map_zero]

/-- The all-rank scattering matrix has a unique mass-one fixed vector. Its identity entry
is nonzero. We use the mass and entry normalization determinants of the period matrix. -/
@[tasep_schubert "lem_exchange_scattering_fixed"]
theorem exists_scattering_fixed (m : ℕ) :
    ∃ F : SpectralVector (m + 2), (∑ w, F w) = 1 ∧ scatteringOp m F = F ∧
      F (Equiv.refl _) ≠ 0 ∧
      ∀ G : SpectralVector (m + 2), (∑ w, G w) = 1 → scatteringOp m G = G → G = F := by
  let e : State m := Equiv.refl _
  let P := scatteringMatrix m
  let M := P ^ (m + 2)
  let Q := withTurn (regularJump m) ^ (m + 2)
  have hG : (toGeneric m).mapMatrix Q = M := by
    rw [show Q = _ from rfl, map_pow, toGeneric_withTurn]
  have hQ : (specialize m).mapMatrix Q = positiveMatrix m ^ (m + 2) := by
    rw [show Q = _ from rfl, map_pow, specialize_withTurn]
  have h₁ : (fixedMatrix M e 1).det ≠ 0 := by
    have h := det_ne_zero_of_specialization (m := m) (fixedMatrix Q e 1)
    rw [map_fixedMatrix, hQ, map_fixedMatrix, hG] at h
    have he {A B : Type} [CommRing A] [CommRing B] (g : A →+* B) :
        g ∘ (1 : State m → A) = 1 := funext fun _ => map_one g
    rw [he (specialize m), he (toGeneric m)] at h
    exact h (det_fixedMatrix_mass_ne_zero e (pow_nonneg (m + 2))
      (positiveMatrix_pow_colSum _) positiveMatrix_reaches)
  have h₂ : (fixedMatrix M e (fun j => if j = e then 1 else 0)).det ≠ 0 := by
    have h := det_ne_zero_of_specialization (m := m)
      (fixedMatrix Q e (fun j => if j = e then 1 else 0))
    rw [map_fixedMatrix, hQ, map_fixedMatrix, hG] at h
    simp only [Function.comp_def, apply_ite, map_one, map_zero] at h
    exact h (det_fixedMatrix_entry_ne_zero e (pow_nonneg (m + 2))
      (positiveMatrix_pow_colSum _) positiveMatrix_reaches)
  have hm (k : ℕ) (w : State m) : ∑ i, (P ^ k) i w = 1 := by
    induction k generalizing w with
    | zero => simp [Matrix.one_apply]
    | succ k ih => rw [pow_succ]; exact mul_colSum _ _ ih scatteringMatrix_colSum w
  obtain ⟨F, ⟨hf, hs⟩, hu⟩ := existsUnique_fixed_mass M e (hm _) h₁
  have hfix : P *ᵥ F = F := by
    apply hu
    refine ⟨?_, (sum_mulVec_of_colSum P scatteringMatrix_colSum F).trans hs⟩
    have hcomm : M * P = P * M := by
      change P ^ (m + 2) * P = P * P ^ (m + 2)
      rw [← pow_succ, ← pow_succ']
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec, hf]
  refine ⟨F, hs, (scatteringOp_mulVec F).trans hfix, ?_, ?_⟩
  · intro hz
    let A := fixedMatrix M e (fun j => if j = e then 1 else 0)
    have ha : A *ᵥ F = A *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      funext i
      change F e = 0 at hz
      simp [A, fixedMatrix_mulVec, hf, ite_mul, hz]
    have hf₀ := Matrix.mulVec_injective_of_det_ne_zero h₂ ha
    simp [hf₀] at hs
  · intro G hg hgp
    rw [scatteringOp_mulVec] at hgp
    apply hu G ⟨?_, hg⟩
    have hpow (k : ℕ) : P ^ k *ᵥ G = G := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hgp, ih]
    exact hpow _

end TasepSchubert.Exchange
