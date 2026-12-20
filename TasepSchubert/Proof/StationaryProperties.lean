/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Inputs
public import TasepSchubert.Defs.Spectral
public import TasepSchubert.Definitions
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TasepSchubert.Defs.Moves
import TasepSchubert.Proof.Encoding
import TasepSchubert.Proof.Maximality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Basic.ExistsUnique
import Mathlib.Data.Finset.Sigma
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Elementary properties of the stationary weights

The normalization and rate product agree at the identity. Killing the second alphabet
collects the rate factors into powers of initial products of particle variables. Spectral
rotation yields ordinary rotation invariance, while taking homogeneous components in the
flux equations gives homogeneity under Cantini's uniqueness input.
-/

public section

open scoped BigOperators
open MvPolynomial

namespace TasepSchubert

/-- Taking the constant site coefficient of the spectral rotation equation gives rotation
invariance of the ordinary weights. -/
theorem IsSpectralFamily.steady_rotate {n : ℕ} {ψ : Equiv.Perm (Fin n) → WeightPoly}
    {G : Equiv.Perm (Fin n) → SitePoly n} (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) : ψ ((finRotate n).symm.trans w) = ψ w := by
  rw [← hG.constant ((finRotate n).symm.trans w), ← hG.constant w, hG.rotate w]
  simp only [← constantCoeff_eq, constantCoeff_rename]

/-- Every cyclic shift of a word has the same weight, given a normalized spectral family. -/
theorem IsSpectralFamily.steady_cyclic_shift {n : ℕ} {ψ : Equiv.Perm (Fin n) → WeightPoly}
    {G : Equiv.Perm (Fin n) → SitePoly n} (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (k : ℕ) : ψ ((finRotate n ^ k).trans w) = ψ w := by
  change ψ (w * finRotate n ^ k) = ψ w
  have hstep (v : Equiv.Perm (Fin n)) : ψ (v * finRotate n) = ψ v := by
    have h := hG.steady_rotate ((finRotate n).trans v)
    change ψ ((v * finRotate n) * (finRotate n)⁻¹) = ψ (v * finRotate n) at h
    simpa only [mul_inv_cancel_right] using h.symm
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, hstep, ih]

/-- The normalized weights are unchanged by right rotation, given the cited spectral input. -/
theorem IsSteadyState.rotate_of_cantiniExchange (hex : CantiniExchange) {n : ℕ} (hn : 3 ≤ n)
    {ψ : Equiv.Perm (Fin n) → WeightPoly} (hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n)) :
    ψ ((finRotate n).symm.trans w) = ψ w := by
  obtain ⟨G, hG⟩ := hex hn ψ hψ
  exact hG.steady_rotate w

/-- The canonical rate product at the identity is the prescribed normalization. -/
theorem eta_refl (n : ℕ) : eta (Equiv.refl (Fin n)) = identityWeight n := by
  classical
  calc
    eta (Equiv.refl (Fin n)) =
        ∏ r ∈ Finset.Icc 1 (n - 2), ∏ h ∈ Finset.Icc (r + 2) n,
          ∏ p ∈ Finset.Icc 1 r, particleRate n p h := by
      unfold eta
      apply Finset.prod_congr rfl
      intro r hr
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hr
      rw [cSet_of_fixesPrefix_succ (show FixesPrefix (r + 1) (Equiv.refl (Fin n)) from
        fun _ _ => rfl) (by omega)]
    _ = ∏ h ∈ Finset.Icc 1 n, ∏ p ∈ Finset.Icc 1 (h - 1),
          ∏ _r ∈ Finset.Icc p (h - 2), particleRate n p h := by
      simp only [Finset.prod_sigma']
      refine Finset.prod_nbij' (fun t => ⟨t.2.1, ⟨t.2.2, t.1⟩⟩)
        (fun t => ⟨t.2.2, ⟨t.1, t.2.1⟩⟩) ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
        (fun _ _ => rfl)
      · rintro ⟨r, h, p⟩ ht
        simp only [Finset.mem_sigma, Finset.mem_Icc] at ht ⊢
        omega
      · rintro ⟨h, p, r⟩ ht
        simp only [Finset.mem_sigma, Finset.mem_Icc] at ht ⊢
        omega
    _ = identityWeight n := by
      unfold identityWeight
      apply Finset.prod_congr rfl
      intro h hh
      apply Finset.prod_congr rfl
      intro p hp
      rw [Finset.prod_const, Nat.card_Icc]
      have := Finset.mem_Icc.mp hp
      congr 1
      omega

/-- At the identity, the normalized stationary weight is exactly the canonical rate product. -/
theorem IsSteadyState.identity_eq_eta {n : ℕ} {ψ : Equiv.Perm (Fin n) → WeightPoly}
    (hψ : IsSteadyState ψ) : ψ (Equiv.refl (Fin n)) = eta (Equiv.refl (Fin n)) :=
  hψ.1.trans (eta_refl n).symm

/-- At `u = 0`, each member of `C_r(w)` contributes the same product `x_1 ⋯ x_r`. -/
theorem specializeUZero_eta {n : ℕ} (w : Equiv.Perm (Fin n)) :
    specializeUZero (eta w) =
      ∏ r ∈ Finset.Icc 1 (n - 2), (∏ p ∈ Finset.Icc 1 r, xVar p) ^ (cSet w r).card := by
  simp only [eta, map_prod, particleRate, specializeUZero_jumpRate, Finset.prod_const]

/-- For each upper label, reflect the intervening-label counts onto `0, …, h - 2`. -/
private theorem sum_gap (h : ℕ) :
    (∑ p ∈ Finset.Icc 1 (h - 1), (h - p - 1)) = (h - 1).choose 2 := by
  rw [Nat.choose_two_right, ← Finset.sum_range_id]
  refine Finset.sum_nbij' (fun p => h - p - 1) (fun j => h - j - 1) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  all_goals
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
    omega

/-- The normalization counts triples of distinct particle labels in increasing order. -/
private theorem sum_normalization_exponents (n : ℕ) :
    (∑ h ∈ Finset.Icc 1 n, ∑ p ∈ Finset.Icc 1 (h - 1), (h - p - 1)) = n.choose 3 := by
  simp only [sum_gap]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.choose_succ_succ]
    simp [add_comm]

/-- Each rate is a sum of two variables and is therefore homogeneous of degree one. -/
private theorem particleRate_isHomogeneous (n p h : ℕ) : (particleRate n p h).IsHomogeneous 1 :=
  (isHomogeneous_X ℤ (Sum.inl p)).add (isHomogeneous_X ℤ (Sum.inr (n + 1 - h)))

/-- The prescribed normalization is homogeneous of degree `n.choose 3`. -/
theorem identityWeight_isHomogeneous (n : ℕ) : (identityWeight n).IsHomogeneous (n.choose 3) := by
  rw [← sum_normalization_exponents, identityWeight]
  apply IsHomogeneous.prod
  intro h _
  apply IsHomogeneous.prod
  intro p _
  simpa only [one_mul] using (particleRate_isHomogeneous n p h).pow (h - p - 1)

/-- The outgoing bond rate is either linear or zero. -/
private theorem outgoingRate_isHomogeneous {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    (outgoingRate w i).IsHomogeneous 1 := by
  unfold outgoingRate
  split
  · exact particleRate_isHomogeneous _ _ _
  · apply isHomogeneous_zero

/-- A linear factor shifts the homogeneous component of a product by one degree. -/
private theorem homogeneousComponent_mul_rate {a f : WeightPoly} (ha : a.IsHomogeneous 1)
    (d : ℕ) : homogeneousComponent (d + 1) (a * f) = a * homogeneousComponent d f := by
  rw [mul_comm a f, mul_comm a (homogeneousComponent d f)]
  change weightedHomogeneousComponent (fun _ => (1 : ℕ)) (d + 1) (f * a) =
    weightedHomogeneousComponent (fun _ => (1 : ℕ)) d f * a
  change a.IsWeightedHomogeneous (fun _ => (1 : ℕ)) 1 at ha
  rw [weightedHomogeneousComponent_mul_of_isWeightedHomogeneous_right ha (by omega),
    Nat.add_sub_cancel]

/-- The degree-`n.choose 3` component of a normalized family is again a normalized family. -/
private theorem steady_homogeneousComponent {n : ℕ} {ψ : Equiv.Perm (Fin n) → WeightPoly}
    (hψ : IsSteadyState ψ) :
    IsSteadyState (fun w => homogeneousComponent (n.choose 3) (ψ w)) := by
  constructor
  · simpa only [hψ.1] using homogeneousComponent_eq_self (identityWeight_isHomogeneous n)
  · intro w
    have h := congrArg (homogeneousComponent (n.choose 3 + 1)) (hψ.2 w)
    have hleft : (∑ i : Fin n, outgoingRate w i).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ (fun i _ => outgoingRate_isHomogeneous w i)
    have hright (i : Fin n) : (incomingRate w i).IsHomogeneous 1 :=
      outgoingRate_isHomogeneous (swapAdjacent w i) i
    simp only [map_sum, homogeneousComponent_mul_rate hleft] at h
    exact h.trans (Finset.sum_congr rfl fun i _ => homogeneousComponent_mul_rate (hright i) _)

/-- By Cantini's uniqueness, the family equals its component of the normalization degree. -/
theorem IsSteadyState.isHomogeneous (hCan : CantiniStationarity) {n : ℕ} (hn : 3 ≤ n)
    {ψ : Equiv.Perm (Fin n) → WeightPoly} (hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n)) :
    (ψ w).IsHomogeneous (n.choose 3) := by
  have h := (hCan n hn).unique hψ (steady_homogeneousComponent hψ)
  rw [congrFun h w]
  apply homogeneousComponent_isHomogeneous

/-- A nonzero normalized weight has total degree exactly `n.choose 3`. -/
theorem IsSteadyState.totalDegree_of_ne_zero (hCan : CantiniStationarity) {n : ℕ} (hn : 3 ≤ n)
    {ψ : Equiv.Perm (Fin n) → WeightPoly} (hψ : IsSteadyState ψ) {w : Equiv.Perm (Fin n)}
    (hw : ψ w ≠ 0) : (ψ w).totalDegree = n.choose 3 :=
  (hψ.isHomogeneous hCan hn w).totalDegree hw

end TasepSchubert
