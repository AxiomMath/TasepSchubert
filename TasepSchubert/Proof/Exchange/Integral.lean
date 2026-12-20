/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Spectral
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Localization.FractionRing
import TasepSchubert.Attr
import TasepSchubert.Defs.Moves
import TasepSchubert.Defs.Schubert
import TasepSchubert.Definitions
import TasepSchubert.Proof.Encoding
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.NormNum

/-!
# Integral descent for the spectral exchange system

Over a domain containing the site polynomials, a normalized family satisfying the cleared
exchange and rotation identities is already integral. At each canonical move the rates for
crossing the fixed prefix are precisely the factors removed from the previous `η`. The
polynomial divided difference at each crossing also preserves the site degree box after
multiplication by the exchange factors. No existence result for the exchange system is used.
-/

public section

namespace TasepSchubert.Exchange

open MvPolynomial Finset

/-- The coefficient and site polynomial ring embedded in its fraction field. -/
abbrev SiteFraction (n : ℕ) := FractionRing (SitePoly n)

/-- Relabel the site indeterminates in their fraction field. -/
noncomputable def fractionRename {n : ℕ} (s : Equiv.Perm (Fin n)) :
    SiteFraction n →+* SiteFraction n :=
  IsFractionRing.lift (g := (algebraMap (SitePoly n) (SiteFraction n)).comp (rename s).toRingHom)
    ((IsFractionRing.injective (SitePoly n) (SiteFraction n)).comp
      (rename_injective s s.injective))

/-- Relabeling in the fraction field extends relabeling on polynomials. -/
@[simp] theorem fractionRename_algebraMap {n : ℕ} (s : Equiv.Perm (Fin n)) (f : SitePoly n) :
    fractionRename s (algebraMap (SitePoly n) (SiteFraction n) f) =
      algebraMap (SitePoly n) (SiteFraction n) (rename s f) :=
  IsFractionRing.lift_algebraMap _ _

/-- The descent equations of Section 3.3, cleared of both denominators, in a containing ring. -/
@[expose] def ClearedExchange {n : ℕ} {A : Type*} [CommRing A] (ι : SitePoly n →+* A)
    (S : Equiv.Perm (Fin n) → A →+* A) (F : Equiv.Perm (Fin n) → A) : Prop :=
  ∀ (w : Equiv.Perm (Fin n)) (i j : Fin n), j.val = i.val + 1 → w j < w i →
    let x := xVar ((w j).val + 1)
    let v := vVar n ((w i).val + 1)
    ι (C (x + v) * (X i - X j)) * F ((Equiv.swap i j).trans w) =
      ι ((1 - C v * X i) * (1 + C x * X j)) * (F w - S (Equiv.swap i j) (F w))

/-- Relabeling the sites preserves a uniform degree bound. -/
private theorem degree_rename {n d : ℕ} (s : Equiv.Perm (Fin n)) (f : SitePoly n)
    (hf : ∀ c, degreeOf c f ≤ d) (c : Fin n) : degreeOf c (rename s f) ≤ d := by
  simpa only [s.apply_symm_apply] using
    (degreeOf_rename_of_injective (p := f) s.injective (s.symm c)).le.trans (hf (s.symm c))

/-- A linear site factor contributes at most one to the degree at that site only. -/
private theorem degree_linear {n : ℕ} (a : WeightPoly) (i c : Fin n) :
    degreeOf c (1 + C a * X i : SitePoly n) ≤ if c = i then 1 else 0 := by
  refine (degreeOf_add_le c _ _).trans (max_le ?_ ?_)
  · simp [degreeOf_one]
  · simpa only [degreeOf_C, zero_add, degreeOf_X] using
      (degreeOf_mul_le c (C a : SitePoly n) (X i))

/-- The same bound applies to the linear factors from the second alphabet. -/
private theorem degree_linear_sub {n : ℕ} (a : WeightPoly) (i c : Fin n) :
    degreeOf c (1 - C a * X i : SitePoly n) ≤ if c = i then 1 else 0 := by
  simpa only [map_neg, neg_mul, sub_eq_add_neg] using degree_linear (-a) i c

/-- The identity product has at most `n - 1` factors at each site. -/
private theorem degree_initial {n : ℕ} (c : Fin n) :
    degreeOf c (initialSiteFactors n) ≤ n - 1 := by
  classical
  unfold initialSiteFactors
  apply (degreeOf_prod_le c _ _).trans
  calc
    _ ≤ ∑ i : Fin n, if c = i then n - 1 else 0 := by
      apply sum_le_sum
      intro i _
      apply (degreeOf_mul_le c _ _).trans
      have ha := (degreeOf_prod_le c (range i.val)
        (fun p => (1 + C (xVar (p + 1)) * X i : SitePoly n))).trans
        (sum_le_sum fun p _ => degree_linear (xVar (p + 1)) i c)
      have hb := (degreeOf_prod_le c (range (n - 1 - i.val))
        (fun k => (1 - C (uVar (k + 1)) * X i : SitePoly n))).trans
        (sum_le_sum fun k _ => degree_linear_sub (uVar (k + 1)) i c)
      apply (Nat.add_le_add ha hb).trans
      have hi := i.isLt
      by_cases h : c = i
      · simp [h]; omega
      · simp [h]
    _ = n - 1 := by simp

/-- The site difference has degree exactly one in each of its two variables. -/
private theorem degree_difference {n : ℕ} {i j : Fin n} (hij : i ≠ j) (c : Fin n) :
    degreeOf c (X i - X j : SitePoly n) = (if c = i then 1 else 0) + if c = j then 1 else 0 := by
  by_cases hi : c = i
  · subst c
    have h : degreeOf i (-(X j : SitePoly n)) < degreeOf i (X i : SitePoly n) := by
      simp [degreeOf_neg, degreeOf_X, hij]
    simp [sub_eq_add_neg, degreeOf_add_eq_of_degreeOf_lt h, hij]
  by_cases hj : c = j
  · subst c
    have h : degreeOf j (X i : SitePoly n) < degreeOf j (-(X j : SitePoly n)) := by
      simp [degreeOf_neg, degreeOf_X, Ne.symm hij]
    rw [sub_eq_add_neg, add_comm, degreeOf_add_eq_of_degreeOf_lt h]
    simp [degreeOf_neg, Ne.symm hij]
  rw [ite_eq_right hi, ite_eq_right hj, zero_add]
  apply Nat.eq_zero_of_le_zero
  simpa only [degreeOf_X, ite_eq_right hi, ite_eq_right hj, max_self] using
    degreeOf_sub_le c (X i : SitePoly n) (X j)

/-- A divided difference loses one degree in each involved site, precisely the amount that
can be restored by that site's exchange factor. -/
private theorem degree_crossing {n d : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x v : WeightPoly) (f : SitePoly n) (hf : ∀ c, degreeOf c f ≤ d) (c : Fin n) :
    degreeOf c (((1 - C v * X i) * (1 + C x * X j)) * dividedDifference i j f) ≤ d := by
  by_cases hz : dividedDifference i j f = 0
  · simp [hz, degreeOf_zero]
  have hδ : (X i - X j : SitePoly n) ≠ 0 := fun h => hij (X_injective (sub_eq_zero.mp h))
  have hdegree := degreeOf_mul_eq (n := c) hδ hz
  rw [mul_dividedDifference hij] at hdegree
  have hsub := (degreeOf_sub_le c f (rename (Equiv.swap i j) f)).trans
    (max_le (hf c) (degree_rename (Equiv.swap i j) f hf c))
  have hfac := (degreeOf_mul_le c (1 - C v * X i : SitePoly n) (1 + C x * X j)).trans
    (Nat.add_le_add (degree_linear_sub v i c) (degree_linear x j c))
  apply (degreeOf_mul_le c _ _).trans
  rw [hdegree, degree_difference hij] at hsub
  exact (Nat.add_le_add_right hfac _).trans hsub

/-- Moving the last entry to the front is rotation of the whole word. -/
private theorem move_zero (n : ℕ) (w : Equiv.Perm (Fin n)) :
    move 0 w = (finRotate n).symm.trans w := by
  unfold move
  congr 1
  apply Equiv.ext
  intro c
  apply (finRotate n).injective
  apply Fin.ext
  cases n with
  | zero => exact c.elim0
  | succ n =>
    rw [Equiv.apply_symm_apply, coe_finRotate, movePositions_val]
    simp only [Nat.not_lt_zero, ite_false]
    by_cases hc : c.val = 0
    · have hl : movePositions (n + 1) 0 c = Fin.last n := by
        apply Fin.ext
        simp [movePositions_val, hc]
      simp [hl, hc]
    · have hl : movePositions (n + 1) 0 c ≠ Fin.last n := by
        intro h
        have h' := congrArg Fin.val h
        simp [movePositions_val, hc] at h'
        have := c.isLt
        omega
      simp [hc, hl]
      omega

/-- The next adjacent transposition advances the insertion point. -/
private theorem move_succ {n : ℕ} (w : Equiv.Perm (Fin n)) (i j : Fin n)
    (hij : j.val = i.val + 1) :
    (Equiv.swap i j).trans (move i.val w) = move j.val w := by
  unfold move
  rw [← Equiv.trans_assoc]
  congr 1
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
    simp [Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hi' : c.val ≠ i.val := fun h => hi (Fin.ext h)
  have hj' : c.val ≠ j.val := fun h => hj (Fin.ext h)
  repeat' first | omega | split

/-- Right rotation preserves the circular order of any three sites. -/
private theorem cyclicBetween_rotate {n : ℕ} (a b c : Fin n) :
    cyclicBetween (finRotate n a) (finRotate n b) (finRotate n c) ↔ cyclicBetween a b c := by
  cases n with
  | zero => exact a.elim0
  | succ n =>
    have ha := a.isLt
    have hb := b.isLt
    have hc := c.isLt
    have hlast (i : Fin (n + 1)) : i = Fin.last n ↔ i.val = n :=
      ⟨congrArg Fin.val, fun h => Fin.ext (by simp [h])⟩
    simp only [cyclicBetween, Fin.lt_def, coe_finRotate, hlast]
    repeat' first | omega | split

/-- Every cyclic factor set, hence `η`, is invariant under right rotation. -/
private theorem eta_rotate {n : ℕ} (w : Equiv.Perm (Fin n)) :
    eta ((finRotate n).symm.trans w) = eta w := by
  unfold eta
  apply prod_congr rfl
  intro r _
  have hc : cSet ((finRotate n).symm.trans w) r = cSet w r := by
    by_cases hr : 0 < r ∧ r < n
    · simp only [cSet, dite_eq_left hr, Equiv.symm_trans_apply, Equiv.symm_symm]
      congr 1
      apply filter_congr
      intro h _
      rw [cyclicBetween_rotate]
    · simp [cSet, hr]
  rw [hc]

/-- Each indeterminate rate is nonzero. -/
private theorem rate_ne_zero (n p h : ℕ) : particleRate n p h ≠ 0 := by
  intro he
  have hh := congrArg (MvPolynomial.eval (fun _ : ℕ ⊕ ℕ => (1 : ℤ))) he
  norm_num [particleRate, jumpRate, xVar, uVar] at hh

/-- Cancel one rate from the remaining scalar factors by applying the polynomial divided
difference, followed by the two linear factors in the exchange equation. -/
private theorem cross {n : ℕ} {A : Type*} [CommRing A] [IsDomain A] (ι : SitePoly n →+* A)
    (hι : Function.Injective ι) {S : A →+* A} {i j : Fin n} (hij : i ≠ j)
    (hS : ∀ f, S (ι f) = ι (rename (Equiv.swap i j) f))
    (x v a : WeightPoly) (hrate : x + v ≠ 0) {F₀ F₁ : A} (f : SitePoly n)
    (h₀ : F₀ = ι (C (a * (x + v)) * f))
    (hex : ι (C (x + v) * (X i - X j)) * F₁ =
      ι ((1 - C v * X i) * (1 + C x * X j)) * (F₀ - S F₀)) :
    F₁ = ι (C a * (((1 - C v * X i) * (1 + C x * X j)) * dividedDifference i j f)) := by
  let δ : SitePoly n := X i - X j
  let b : SitePoly n := (1 - C v * X i) * (1 + C x * X j)
  change ι (C (x + v) * δ) * F₁ = ι b * (F₀ - S F₀) at hex
  have hδ : δ ≠ 0 := fun h => hij (X_injective (sub_eq_zero.mp h))
  have hne : ι (C (x + v) * δ) ≠ 0 := fun he =>
    (mul_ne_zero (C_ne_zero.mpr hrate) hδ) (hι (he.trans ι.map_zero.symm))
  apply mul_left_cancel₀ hne
  change ι (C (x + v) * δ) * F₁ = ι (C (x + v) * δ) *
    ι (C a * (b * dividedDifference i j f))
  rw [hex, h₀, hS, map_mul (rename (Equiv.swap i j)), rename_C, ← map_sub, ← mul_sub,
    ← mul_dividedDifference hij, map_mul C]
  simp only [δ, map_mul]
  ac_rfl

/-- A legal move preserves the integral quotient and its degree bound. The induction on
prefix crossings keeps exactly the rates still to be crossed in the scalar coefficient. -/
private theorem integral_move {n : ℕ} {A : Type*} [CommRing A] [IsDomain A]
    (ι : SitePoly n →+* A) (hι : Function.Injective ι)
    (S : Equiv.Perm (Fin n) → A →+* A)
    (hS : ∀ s f, S s (ι f) = ι (rename s f))
    (F : Equiv.Perm (Fin n) → A)
    (hrot : ∀ w, F ((finRotate n).symm.trans w) = S (finRotate n) (F w))
    (hex : ClearedExchange ι S F) {w : Equiv.Perm (Fin n)} {r : ℕ}
    (hr : 0 < r) (hrn : r ≤ n - 2) (hw : FixesPrefix r w)
    (hlast : (w.symm ⟨r, by omega⟩).val + 1 < n) (q : SitePoly n)
    (hq : F w = ι (C (eta w) * q)) (hd : ∀ c, degreeOf c q ≤ n - 1) :
    ∃ p : SitePoly n, F (move r w) = ι (C (eta (move r w)) * p) ∧
      ∀ c, degreeOf c p ≤ n - 1 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let h := w last
  let rate (p : ℕ) := particleRate n p (h.val + 1)
  let a (k : ℕ) := eta (move r w) * ∏ p ∈ Ioc k r, rate p
  have hbig : r ≤ h.val := by
    by_contra! hh
    have he := w.injective (hw h hh)
    have he' := congrArg Fin.val he
    change h.val = n - 1 at he'
    omega
  have hpart (k : ℕ) (hk : k ≤ r) :
      ∃ p : SitePoly n, F (move k w) = ι (C (a k) * p) ∧
        ∀ c, degreeOf c p ≤ n - 1 := by
    induction k with
    | zero =>
      have he : eta w = a 0 := by
        unfold a
        rw [show Ioc 0 r = Icc 1 r by ext p; simp only [mem_Ioc, mem_Icc]; omega]
        exact eta_move hr hrn hw hlast
      refine ⟨rename (finRotate n) q, ?_, degree_rename (finRotate n) q hd⟩
      rw [move_zero, hrot, hq, hS, map_mul, rename_C, he]
    | succ k ih =>
      obtain ⟨f, hf, hdf⟩ := ih (by omega)
      let i : Fin n := ⟨k, by omega⟩
      let j : Fin n := ⟨k + 1, by omega⟩
      have hij : j.val = i.val + 1 := rfl
      have hne : i ≠ j := by intro he; simp [he] at hij
      have hi : move k w i = h := by
        change w (movePositions n k i) = w last
        congr 1
        apply Fin.ext
        simp [movePositions_val, i, last]
      have hj : move k w j = i := by
        change w (movePositions n k j) = i
        have hpos : movePositions n k j = i := Fin.ext (by simp [movePositions_val, i, j])
        rw [hpos]
        exact hw i (show k < r by omega)
      have hdesc : move k w j < move k w i := by
        rw [hi, hj, Fin.lt_def]
        change k < h.val
        omega
      have hs : (Equiv.swap i j).trans (move k w) = move (k + 1) w := move_succ w i j hij
      let x := xVar (k + 1)
      let v := vVar n (h.val + 1)
      have hxv : x + v = rate (k + 1) := rfl
      have hfactor : a k = a (k + 1) * (x + v) := by
        rw [hxv]
        have hI : Ioc k r = Icc (k + 1) r := by
          ext p
          simp only [mem_Ioc, mem_Icc]
          omega
        simp only [a, hI, ← mul_prod_Ioc_eq_prod_Icc hk]
        ac_rfl
      have he := hex (move k w) i j hij hdesc
      dsimp only at he
      rw [hi, hj, hs] at he
      change ι (C (x + v) * (X i - X j)) * F (move (k + 1) w) =
        ι ((1 - C v * X i) * (1 + C x * X j)) *
          (F (move k w) - S (Equiv.swap i j) (F (move k w))) at he
      rw [hfactor] at hf
      refine ⟨_, cross ι hι hne (hS _) x v _ ?_ f hf he, degree_crossing hne x v f hdf⟩
      rw [hxv]
      exact rate_ne_zero _ _ _
  simpa [a] using hpart r le_rfl

/-- Integral descent for a normalized spectral family in a domain. Its components are
multiples of `η` by integral site polynomials of degree at most `n - 1` at each site.
The hypotheses concern a *supplied* family; in particular no solubility is assumed as an
external input. This applies to `SiteFraction n` using `fractionRename`. -/
@[tasep_schubert "lem_exchange_integral_descent"]
theorem integral_of_exchange {n : ℕ} (hn : 3 ≤ n) {A : Type*} [CommRing A] [IsDomain A]
    (ι : SitePoly n →+* A) (hι : Function.Injective ι) (S : Equiv.Perm (Fin n) → A →+* A)
    (hS : ∀ s f, S s (ι f) = ι (rename s f)) (F : Equiv.Perm (Fin n) → A)
    (hbase : F (Equiv.refl _) = ι (C (eta (Equiv.refl (Fin n))) * initialSiteFactors n))
    (hrot : ∀ w, F ((finRotate n).symm.trans w) = S (finRotate n) (F w))
    (hex : ClearedExchange ι S F) (w : Equiv.Perm (Fin n)) :
    ∃ q : SitePoly n, F w = ι (C (eta w) * q) ∧ ∀ c, degreeOf c q ≤ n - 1 := by
  let P (v : Equiv.Perm (Fin n)) :=
    ∃ q : SitePoly n, F v = ι (C (eta v) * q) ∧ ∀ c, degreeOf c q ≤ n - 1
  change P w
  have hcanonical (v : Equiv.Perm (Fin n)) (hv : FixesPrefix 1 v) : P v := by
    refine canonicalMoves_induction (by omega) P ⟨initialSiteFactors n, hbase, degree_initial⟩
      ?_ v hv
    rintro u r hr hrn hu hlast ⟨q, hq, hd⟩
    exact integral_move ι hι S hS F hrot hex hr hrn hu hlast q hq hd
  have hrotate (v : Equiv.Perm (Fin n)) (hv : P v) : P ((finRotate n).symm.trans v) := by
    obtain ⟨q, hq, hd⟩ := hv
    refine ⟨rename (finRotate n) q, ?_, degree_rename _ _ hd⟩
    rw [hrot, hq, hS, map_mul, rename_C, eta_rotate]
  have hreturn (k : ℕ) (h : P (w * finRotate n ^ k)) : P w := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      apply ih
      have hr := hrotate _ h
      change P ((w * finRotate n ^ (k + 1)) * (finRotate n)⁻¹) at hr
      rwa [pow_succ, mul_assoc, mul_inv_cancel_right] at hr
  let _ : NeZero n := ⟨by omega⟩
  let z : Fin n := ⟨0, by omega⟩
  let i := w.symm z
  let v := (finRotate n ^ i.val).trans w
  have hz : (0 : Fin n) = z := Fin.ext (by simp [z])
  have hi : (finRotate n ^ i.val) z = i := by
    rw [← hz, Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate (k := i),
      finCycle_apply, zero_add]
  have hv : v z = z := (congrArg w hi).trans (w.apply_symm_apply z)
  exact hreturn i.val (hcanonical v ((fixesPrefix_one_iff (by omega) v).2 hv))

/-- Recover a polynomial spectral family from an embedded family, taking its steady weights
for now to be its constant site coefficients. Balance is a separate consequence of the cyclic
exchange equations, not a hypothesis of integral descent. -/
theorem spectral_of_exchange {n : ℕ} (hn : 3 ≤ n) {A : Type*} [CommRing A] [IsDomain A]
    (ι : SitePoly n →+* A) (hι : Function.Injective ι) (S : Equiv.Perm (Fin n) → A →+* A)
    (hS : ∀ s f, S s (ι f) = ι (rename s f)) (F : Equiv.Perm (Fin n) → A)
    (hbase : F (Equiv.refl _) = ι (C (eta (Equiv.refl (Fin n))) * initialSiteFactors n))
    (hrot : ∀ w, F ((finRotate n).symm.trans w) = S (finRotate n) (F w))
    (hex : ClearedExchange ι S F) :
    ∃ G : Equiv.Perm (Fin n) → SitePoly n, (∀ w, F w = ι (G w)) ∧
      (∀ w, C (eta w) ∣ G w) ∧ IsSpectralFamily (fun w => (G w).coeff 0) G := by
  classical
  choose q hq hd using integral_of_exchange hn ι hι S hS F hbase hrot hex
  let G (w : Equiv.Perm (Fin n)) : SitePoly n := C (eta w) * q w
  have hG (w : Equiv.Perm (Fin n)) : F w = ι (G w) := hq w
  have hbase' : G (Equiv.refl _) = C (eta (Equiv.refl (Fin n))) * initialSiteFactors n :=
    hι ((hG _).symm.trans hbase)
  refine ⟨G, hG, fun w => ⟨q w, rfl⟩, ⟨fun _ => rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro w a ha c
    apply degreeOf_le_iff.mp _ a ha
    exact (degreeOf_C_mul_le _ _ _).trans (hd w c)
  · rw [hbase']
    simp [← constantCoeff_eq, initialSiteFactors]
  · intro w
    apply hι
    rw [← hG, ← hS, ← hG, hrot]
  · intro w i j hij hdesc
    apply hι
    have he := hex w i j hij hdesc
    dsimp only at he ⊢
    rw [hG ((Equiv.swap i j).trans w), hG w, hS] at he
    simpa only [map_mul, map_add, map_sub, vVar, xVar, uVar, Nat.add_sub_add_right] using he

end TasepSchubert.Exchange
