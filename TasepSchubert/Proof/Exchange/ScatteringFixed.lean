/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Exchange.Circuit
import TasepSchubert.Attr
import TasepSchubert.Proof.Exchange.SweepMatrix
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Perm

/-!
# Recovering all exchange equations from one fixed vector

The local relations imply the scattering word identities. Applying them on the affine space
of mass-one vectors gives the cyclic system from a unique normalized fixed point.
-/

@[expose] public section

open scoped BigOperators

namespace TasepSchubert.Exchange

variable {m : ℕ}

/-- Vectors normalized to have total mass one. -/
private abbrev MassOne (m : ℕ) := {F : SpectralVector (m + 2) // ∑ w, F w = 1}

/-- Endomorphisms that preserve the affine space of mass-one vectors. -/
private def massPreserving (m : ℕ) : Submonoid (Function.End (SpectralVector (m + 2))) where
  carrier := {f | ∀ F, (∑ w, F w) = 1 → (∑ w, f F w) = 1}
  one_mem' := fun _ h => h
  mul_mem' := by
    intro f g hf hg
    change ∀ F, (∑ w, F w) = 1 → (∑ w, f (g F) w) = 1
    exact fun F h => hf (g F) (hg F h)

/-- Restrict an endomorphism preserving the normalization to mass-one vectors. -/
private def onMass (m : ℕ) : massPreserving m →* Function.End (MassOne m) where
  toFun f F := ⟨f.val F.val, f.property F.val F.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Local linear updates preserve mass, and parameter relabeling fixes the scalar one. -/
private theorem cyclicBond_mass (m k : ℕ) : cyclicBond m k ∈ massPreserving m := by
  intro F hF
  let i := cyclicSite m k
  let j := cyclicSite m (k + 1)
  let S := fractionRename (cyclicSwap m k)
  change (∑ w, bondUpdate labelX labelV (siteT i) (siteT j) i j (S ∘ F) w) = 1
  rw [sum_bondUpdate]
  change (∑ w, S (F w)) = 1
  rw [← map_sum, hF, map_one]

/-- Rotation preserves the normalization by reindexing the sum and relabeling the variables. -/
private theorem rotateOp_mass (s : Equiv.Perm (Fin (m + 2))) : rotateOp s ∈ massPreserving m := by
  intro F hF
  change (∑ w, fractionRename s (F (s.trans w))) = 1
  rw [← map_sum, show (∑ w, F (s.trans w)) = ∑ w, F w from
    Equiv.sum_comp (Equiv.mulRight s) F, hF, map_one]

/-- Restricting a string of operators commutes with forming its product. -/
private theorem map_bondString {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N)
    (s : ℕ → M) (l k : ℕ) : φ (bondString s l k) = bondString (φ ∘ s) l k := by
  induction k with
  | zero => exact map_one φ
  | succ k ih => simp only [bondString, map_mul, ih, Function.comp_apply]

/-- A unique mass-one fixed vector of the circuit satisfies all the exchange equations. -/
@[tasep_schubert "lem_exchange_cyclic_fixed"]
theorem exchange_of_scatteringOp (F : SpectralVector (m + 2)) (hF : ∑ w, F w = 1)
    (hp : scatteringOp m F = F) (hu : ∀ G : SpectralVector (m + 2),
      (∑ w, G w) = 1 → scatteringOp m G = G → G = F) :
    RationalExchange F ∧
      ∀ w, F ((finRotate (m + 2)).symm.trans w) = fractionRename (finRotate (m + 2)) (F w) := by
  let R := finRotate (m + 2)
  let b (k : ℕ) : massPreserving m := ⟨cyclicBond m k, cyclicBond_mass m k⟩
  let r : massPreserving m := ⟨rotateOp R, rotateOp_mass R⟩
  let f : MassOne m := ⟨F, hF⟩
  let φ := onMass m
  let p := r * bondString b 0 (m + 1)
  have hforget : (p : Function.End (SpectralVector (m + 2))) = scatteringOp m := by
    change (massPreserving m).subtype p = _
    rw [map_mul, map_bondString]
    rfl
  have hinv : b 0 * b 0 = 1 := Subtype.ext (bondOp_square _ _)
  have ne (i j : ℕ) (hij : i < j) (hj : j ≤ m + 1) : cyclicSite m i ≠ cyclicSite m j := by
    intro h
    have h' := congrArg Fin.val h
    rw [cyclicSite_val (by omega), cyclicSite_val (by omega)] at h'
    omega
  have hfar (i j : ℕ) (hij : i + 1 < j) (hj : j ≤ m) : Commute (b i) (b j) :=
    Subtype.ext (bondOp_far _ _ _ _ (ne _ _ (by omega) (by omega))
      (ne _ _ (by omega) (by omega)) (ne _ _ (by omega) (by omega))
      (ne _ _ (by omega) (by omega))).eq
  have hbraid (i : ℕ) (hi : i < m) : b (i + 1) * b i * b (i + 1) = b i * b (i + 1) * b i :=
    Subtype.ext (bondOp_braid _ _ _ (ne _ _ (by omega) (by omega))
      (ne _ _ (by omega) (by omega)) (ne _ _ (by omega) (by omega)))
  have hshift (i : ℕ) (_ : i < m) : b (i + 1) * r = r * b i := by
    apply Subtype.ext
    change cyclicBond m (i + 1) * rotateOp R = rotateOp R * cyclicBond m i
    symm
    simpa only [R, cyclicBond, finRotate_cyclicSite] using
      rotateOp_bondOp R (cyclicSite m i) (cyclicSite m (i + 1))
  have hwrap : b 0 * (r * r) = (r * r) * b m := by
    apply Subtype.ext
    change cyclicBond m 0 * (rotateOp R * rotateOp R) = _
    change _ = (rotateOp R * rotateOp R) * cyclicBond m m
    simp only [rotateOp_mul, cyclicBond]
    have h₀ : (R * R) (cyclicSite m m) = cyclicSite m 0 := by
      simp only [R, Equiv.Perm.mul_apply, finRotate_cyclicSite, Nat.add_assoc, cyclicSite_wrap]
    have h₁ : (R * R) (cyclicSite m (m + 1)) = cyclicSite m 1 := by
      rw [Equiv.Perm.mul_apply, show R (cyclicSite m (m + 1)) = cyclicSite m 0 from
        (finRotate_cyclicSite _).trans (cyclicSite_wrap m), finRotate_cyclicSite]
    simpa only [h₀, h₁] using (rotateOp_bondOp (R * R) (cyclicSite m m)
      (cyclicSite m (m + 1))).symm
  obtain ⟨hc, hc'⟩ := scatteringWord_commutes b r m hfar hbraid hinv hshift hwrap
  have hpmap : φ p = φ r * bondString (φ ∘ b) 0 (m + 1) := by rw [map_mul, map_bondString]
  have hinv' : (φ ∘ b) 0 * (φ ∘ b) 0 = 1 := by
    change φ (b 0) * φ (b 0) = 1
    rw [← map_mul, hinv, map_one]
  have hp' : φ p • f = f := Subtype.ext (by change p.val F = F; rwa [hforget])
  have hu' (g : MassOne m) (hg : φ p • g = g) : g = f := by
    apply Subtype.ext
    apply hu g.val g.property
    have he := congrArg Subtype.val hg
    change p.val g.val = g.val at he
    rwa [hforget] at he
  obtain ⟨hfb, hfr⟩ := fixed_of_scatteringWord (φ ∘ b) (φ r) m hinv' f
    (fun j hj => by rw [← hpmap]; exact (hc j hj).map φ)
    (by
      rw [← hpmap]
      change Commute (φ p) (φ (b 0) * φ p * φ (b 0))
      rw [← map_mul, ← map_mul]
      exact hc'.map φ)
    (hpmap ▸ hp') (fun g hg => hu' g (hpmap.symm ▸ hg))
  have hrot : rotateOp R F = F := congrArg Subtype.val hfr
  have hb (j : ℕ) (hj : j ≤ m) : cyclicBond m j F = F := congrArg Subtype.val (hfb j hj)
  have hw : cyclicBond m (m + 1) F = F := by
    have h := rotateOp_bondOp R (cyclicSite m m) (cyclicSite m (m + 1))
    have he : rotateOp R * cyclicBond m m = cyclicBond m (m + 1) * rotateOp R := by
      simpa only [R, cyclicBond, finRotate_cyclicSite] using h
    have he' := congrFun he F
    change rotateOp R (cyclicBond m m F) = cyclicBond m (m + 1) (rotateOp R F) at he'
    rw [hb m le_rfl, hrot] at he'
    exact he'.symm
  refine ⟨?_, fun w => ?_⟩
  · intro w i
    apply bondOp_fixed_exchange F i _ w
    obtain ⟨j, hj⟩ : ∃ j ≤ m + 1, i = cyclicSite m j :=
      ⟨i.val, by have h := i.isLt; omega, (cyclicSite_val_index i).symm⟩
    obtain ⟨hj, rfl⟩ := hj
    rw [nextSite_cyclicSite]
    change cyclicBond m j F = F
    by_cases h : j = m + 1
    · rwa [h]
    · exact hb j (by omega)
  · have h := congrFun hrot (R.symm.trans w)
    change fractionRename R (F (R.trans (R.symm.trans w))) = _ at h
    rwa [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans, eq_comm] at h

end TasepSchubert.Exchange
