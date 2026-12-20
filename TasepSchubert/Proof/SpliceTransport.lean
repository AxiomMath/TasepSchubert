/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Moves
public import TasepSchubert.Defs.Residue
public import TasepSchubert.Defs.Spectral
public import TasepSchubert.Proof.Splice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Logic.Equiv.Basic
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import TasepSchubert.Defs.Schubert

/-!
# Transport along a prefix

The site-symmetric factor can be built into an additive operator commuting with the swaps.
-/

public section

namespace TasepSchubert.SpectralProof

open MvPolynomial

/-- Moving the last position to site zero is a right rotation of the entire word. -/
private theorem movePositions_zero (n : ℕ) : movePositions n 0 = (finRotate n).symm := by
  apply Equiv.ext
  intro c
  apply (finRotate n).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  cases n with
  | zero => exact Fin.elim0 c
  | succ n =>
    rw [coe_finRotate, movePositions_val]
    simp only [Nat.not_lt_zero, ite_false]
    by_cases hc : c.val = 0
    · have hl : movePositions (n + 1) 0 c = Fin.last n := Fin.ext (by
        simp [movePositions_val, hc])
      simp [hl, hc]
    · have hl : movePositions (n + 1) 0 c ≠ Fin.last n := by
        intro he
        have he' := congrArg Fin.val he
        simp [movePositions_val, hc] at he'
        have := c.isLt
        omega
      simp [hl, hc]
      omega

/-- One adjacent swap advances the insertion site by one. -/
private theorem movePositions_step {n : ℕ} (i j : Fin n) (hij : j.val = i.val + 1) :
    (Equiv.swap i j).trans (movePositions n i.val) = movePositions n j.val := by
  apply Equiv.ext
  intro c
  apply Fin.ext
  simp only [Equiv.trans_apply, movePositions_val]
  by_cases hi : c = i
  · subst c
    simp only [Equiv.swap_apply_left]
    repeat' first | omega | split
  by_cases hj : c = j
  · subst c
    simp only [Equiv.swap_apply_right, Nat.lt_irrefl, ite_false, ite_true]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hi' : c.val ≠ i.val := fun h => hi (Fin.ext h)
  have hj' : c.val ≠ j.val := fun h => hj (Fin.ext h)
  repeat' first | omega | split

/-- Renaming the sites redirects evaluation to the renamed site. -/
private theorem rename_atSite_transport {n : ℕ} (σ : Fin n → Fin n) (c : Fin n)
    (p : Polynomial WeightPoly) : rename σ (atSite c p) = atSite (σ c) p := by
  have he : (rename σ).toRingHom.comp (atSite c) = atSite (σ c) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [atSite]
    · simp [atSite]
  exact DFunLike.congr_fun he p

/-- The current frame is symmetric at the next bond, and the exchange factors update it. -/
private theorem frame_transport_step {n : ℕ} {r : ℕ} (i j h : Fin n)
    (hij : j.val = i.val + 1) (hjr : j.val ≤ r) :
    rename (Equiv.swap i j) (frame r i.val h) = frame r i.val h ∧
      frame r j.val h = atSite i (Q n (h.val + 1)) *
        (1 + C (xVar (i.val + 1)) * X j) * frame r i.val h := by
  let F (k : ℕ) (c : Fin n) := if c.val < k then P c.val * Q n (h.val + 1)
    else if c.val = k then P k else if c.val ≤ r then P (c.val - 1) else 1
  have fi : F i.val i = P i.val := by simp [F]
  have fj : F i.val j = P i.val := by
    simp [F, hij, show i.val + 1 ≤ r by omega]
  have fii : F j.val i = P i.val * Q n (h.val + 1) := by
    simp [F, hij]
  have fjj : F j.val j = P j.val := by simp [F]
  refine ⟨?_, ?_⟩
  · change rename (Equiv.swap i j) (∏ c, atSite c (F i.val c)) = ∏ c, atSite c (F i.val c)
    rw [map_prod]
    simp_rw [rename_atSite_transport]
    calc
      _ = ∏ c, atSite (Equiv.swap i j c) (F i.val (Equiv.swap i j c)) := by
        apply Finset.prod_congr rfl
        intro c _
        by_cases hi : c = i
        · simp [hi, fi, fj]
        by_cases hj : c = j
        · simp [hj, fi, fj]
        simp [Equiv.swap_apply_of_ne_of_ne hi hj]
      _ = _ := Equiv.prod_comp (Equiv.swap i j) (fun c => atSite c (F i.val c))
  · let qi := atSite i (Q n (h.val + 1))
    let xj : SitePoly n := 1 + C (xVar (i.val + 1)) * X j
    change (∏ c, atSite c (F j.val c)) = qi * xj * ∏ c, atSite c (F i.val c)
    have hqi : (∏ c : Fin n, if c = i then qi else 1) = qi := by
      rw [Finset.prod_eq_single i] <;> simp_all
    have hxj : (∏ c : Fin n, if c = j then xj else 1) = xj := by
      rw [Finset.prod_eq_single j] <;> simp_all
    rw [← hqi, ← hxj, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro c _
    have hij' : i ≠ j := by intro he; simp [he] at hij
    by_cases hi : c = i
    · subst c
      simp [fii, fi, qi, hij']
      ac_rfl
    by_cases hj : c = j
    · subst c
      have hp : P j.val = P i.val * (1 + Polynomial.C (xVar (i.val + 1)) * Polynomial.X) := by
        rw [hij, P, Finset.prod_range_succ]
        rfl
      have hx : atSite j (1 + Polynomial.C (xVar (i.val + 1)) * Polynomial.X) = xj := by
        simp [atSite, xj]
      rw [ite_eq_right (Ne.symm hij'), ite_eq_left rfl, one_mul, fj, fjj, hp, map_mul, hx,
        mul_comm]
    simp only [hi, hj, ite_false, one_mul]
    congr 1
    have hi' : c.val ≠ i.val := fun he => hi (Fin.ext he)
    have hj' : c.val ≠ j.val := fun he => hj (Fin.ext he)
    by_cases hci : c.val < i.val
    · simp [F, hci, show c.val < j.val by omega]
    · simp [F, hci, hi', hj', show ¬ c.val < j.val by omega]

/-- Propagate a factored rotated weight to a moved weight by the prefix exchange equations. -/
@[tasep_schubert "lem_coeff_transport"]
theorem transport {n m : ℕ} (v : Equiv.Perm (Fin n)) (r : Fin n) (hr : 0 < r.val)
    (hv : FixesPrefix r.val v) {ψ : Equiv.Perm (Fin n) → WeightPoly}
    {G : Equiv.Perm (Fin n) → SitePoly n} (hG : IsSpectralFamily ψ G)
    (K : MvPolynomial (Fin n) (MovePolynomial m) →+ SiteSeries n)
    (hscalar : ∀ (p : SitePoly n) g, K (promote p * g) = (p : SiteSeries n) * K g)
    (hswap : ∀ (i j : Fin n), j.val = i.val + 1 → j ≤ r → ∀ g,
      K (rename (Equiv.swap i j) g) = MvPowerSeries.rename (Equiv.swap i j) (K g))
    (g : MvPolynomial (Fin n) (MovePolynomial m))
    (hstart : (G ((finRotate n).symm.trans v) : SiteSeries n) =
      (frame r.val 0 (v ⟨n - 1, by omega⟩) : SiteSeries n) * K g) :
    MvPowerSeries.C (∏ p ∈ Finset.Icc 1 r.val,
      particleRate n p ((v ⟨n - 1, by omega⟩).val + 1)) *
      (G (move r.val v) : SiteSeries n) =
        (frame r.val r.val (v ⟨n - 1, by omega⟩) : SiteSeries n) * K (chainDD r.val g) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let h := v last
  let rate (p : ℕ) := particleRate n p (h.val + 1)
  let A (k : ℕ) : SiteSeries n := MvPowerSeries.C (∏ p ∈ Finset.Icc 1 k, rate p)
  have hlarge : r.val ≤ h.val := by
    by_contra! hsmall
    have he := v.injective (hv h hsmall)
    have he' := congrArg Fin.val he
    change h.val = n - 1 at he'
    omega
  have htransport (k : ℕ) (hk : k ≤ r.val) :
      A k * (G (move k v) : SiteSeries n) =
        (frame r.val k h : SiteSeries n) * K (chainDD k g) := by
    induction k with
    | zero =>
      simpa [A, move, movePositions_zero, chainDD, h, last] using hstart
    | succ k ih =>
      let i : Fin n := ⟨k, by omega⟩
      let j : Fin n := ⟨k + 1, by omega⟩
      have hij : j.val = i.val + 1 := rfl
      have hne : i ≠ j := by intro he; simp [he] at hij
      have hi : move k v i = h := by
        change v (movePositions n k i) = v last
        congr 1
        apply Fin.ext
        simp [movePositions_val, i, last]
      have hj : move k v j = i := by
        change v (movePositions n k j) = i
        have hpos : movePositions n k j = i := Fin.ext (by simp [movePositions_val, i, j])
        rw [hpos]
        exact hv i (show k < r.val by omega)
      have hstep : (Equiv.swap i j).trans (move k v) = move (k + 1) v := by
        change (Equiv.swap i j).trans ((movePositions n i.val).trans v) =
          (movePositions n j.val).trans v
        rw [← Equiv.trans_assoc, movePositions_step i j hij]
      have hdesc : move k v j < move k v i := by
        rw [hi, hj, Fin.lt_def]
        change k < h.val
        omega
      let d : SitePoly n := X i - X j
      let q := atSite i (Q n (h.val + 1))
      let x : SitePoly n := 1 + C (xVar (k + 1)) * X j
      have hex : C (rate (k + 1)) * d * G (move (k + 1) v) =
          q * x * (G (move k v) - rename (Equiv.swap i j) (G (move k v))) := by
        have he := hG.exchange (move k v) i j hij hdesc
        dsimp only at he
        rw [hi, hj, hstep] at he
        simpa [rate, particleRate, jumpRate, q, Q, atSite, vVar, x, xVar, uVar, d,
          Nat.add_sub_add_right, i] using he
      let S := (MvPowerSeries.rename (R := WeightPoly) (Equiv.swap i j)).toRingHom
      have hA : S (A k) = A k := by simp [S, A]
      have hAsucc : A (k + 1) = A k * MvPowerSeries.C (rate (k + 1)) := by
        simp [A, Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]
      have hF := frame_transport_step i j h hij (show j.val ≤ r.val from hk)
      have hFS : S (frame r.val k h : SiteSeries n) = frame r.val k h := by
        change MvPowerSeries.rename (Equiv.swap i j) (frame r.val i.val h : SiteSeries n) = _
        rw [MvPowerSeries.rename_coe, hF.1]
      have hFnext : (frame r.val (k + 1) h : SiteSeries n) =
          (q : SiteSeries n) * (x : SiteSeries n) * (frame r.val k h : SiteSeries n) := by
        simpa only [map_mul, coeToMvPowerSeries.ringHom_apply] using
          congrArg MvPolynomial.coeToMvPowerSeries.ringHom hF.2
      let gk := chainDD k g
      have hgk : chainDD (k + 1) g = dividedDifference i j gk := by
        simp [chainDD, List.range_succ, List.foldl_append, gk, j.isLt, i, j]
      have hdiff : K gk - S (K gk) = (d : SiteSeries n) * K (chainDD (k + 1) g) := by
        have hs : S (K gk) = K (rename (Equiv.swap i j) gk) :=
          (hswap i j hij (show j ≤ r from hk) gk).symm
        rw [hs, ← map_sub, hgk]
        rw [← mul_dividedDifference hne gk]
        simpa only [d, map_sub, MvPolynomial.map_X] using
          hscalar d (dividedDifference i j gk)
      have ih' := ih (by omega)
      have hs := congrArg S ih'
      simp only [map_mul, hA, hFS] at hs
      have hdiffG : A k * ((G (move k v) : SiteSeries n) - S (G (move k v))) =
          (frame r.val k h : SiteSeries n) * ((d : SiteSeries n) * K (chainDD (k + 1) g)) := by
        rw [mul_sub, ih', hs, ← mul_sub, hdiff]
      have hexS := congrArg MvPolynomial.coeToMvPowerSeries.ringHom hex
      simp only [map_mul, map_sub, coeToMvPowerSeries.ringHom_apply, coe_C,
        ← MvPowerSeries.rename_coe] at hexS
      have hd : (d : SiteSeries n) ≠ 0 := by
        intro he
        have hd' : d = 0 := coe_injective (Fin n) WeightPoly (by simpa only [coe_zero] using he)
        exact hne (X_injective (sub_eq_zero.mp hd'))
      apply mul_left_cancel₀ hd
      calc
        _ = A k * (MvPowerSeries.C (rate (k + 1)) * (d : SiteSeries n) *
            (G (move (k + 1) v) : SiteSeries n)) := by rw [hAsucc]; ac_rfl
        _ = (q : SiteSeries n) * (x : SiteSeries n) *
            (A k * ((G (move k v) : SiteSeries n) - S (G (move k v)))) := by
          rw [hexS]
          ac_rfl
        _ = _ := by rw [hdiffG, hFnext]; ac_rfl
  exact htransport r.val le_rfl

end TasepSchubert.SpectralProof
