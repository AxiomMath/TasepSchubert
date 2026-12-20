/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.SpliceOutside
public import TasepSchubert.Proof.SpliceInsert
public import TasepSchubert.Proof.SpliceRotate
public import TasepSchubert.Proof.SpliceTransport
public import TasepSchubert.Proof.DividedDifference
import TasepSchubert.Proof.Encoding
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A spectral induction step

The old residue, multiplied by the symmetric factors common to every crossing, is the
additive operator to which the prefix transport applies. The weighted divided difference
identity can then be applied over the old move ring, before taking that residue.
-/

public noncomputable section

namespace TasepSchubert.SpectralProof

variable {m n : ℕ}

/-- Coercion from site polynomials to site series as a ring homomorphism. -/
private abbrev up {A : Type*} [CommSemiring A] :
    MvPolynomial (Fin n) A →+* MvPowerSeries (Fin n) A :=
  MvPolynomial.coeToMvPowerSeries.ringHom

/-- A promoted site polynomial embeds as the series with promoted coefficients. -/
private theorem up_promote (p : SitePoly n) :
    up (promote (m := m) p) = MvPowerSeries.map MvPolynomial.C (up p) := by
  ext1 d
  simp [up, promote, MvPolynomial.coeff_map]

/-- Multipliers with no move variables can be taken outside coefficient extraction. -/
private theorem extract_mul (b : Fin m → ℕ) (p : SitePoly n)
    (F : MvPowerSeries (Fin n) (MovePolynomial m)) :
    residueSeries b (up (promote p) * F) = up p * residueSeries b F := by
  rw [up_promote]
  ext1 d
  simp only [coeff_residueSeries, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_map, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  change residue b (algebraMap WeightPoly (MovePolynomial m) _ * _) = _
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Site permutation only reindexes the coefficients being extracted. -/
private theorem extract_rename (b : Fin m → ℕ) (e : Equiv.Perm (Fin n))
    (F : MvPowerSeries (Fin n) (MovePolynomial m)) :
    residueSeries b (MvPowerSeries.rename e F) = MvPowerSeries.rename e (residueSeries b F) := by
  ext1 d
  simp only [coeff_residueSeries, MvPowerSeries.coeff_rename, map_sum]

/-- Multiply by the invariant core around the old extraction. -/
private def action (t : Fin m → ℕ) (u : SiteSeries n) :
    MvPolynomial (Fin n) (MovePolynomial m) →+ SiteSeries n where
  toFun g := u * residueSeries (residueBounds n t) (carry n t * up g)
  map_zero' := by
    simp only [map_zero, mul_zero]
    suffices residueSeries (residueBounds n t) (0 : MvPowerSeries (Fin n) _) = 0 by
      rw [this, mul_zero]
    ext d
    simp
  map_add' a b := by
    rw [map_add, mul_add, ← mul_add u]
    congr 1
    ext1 d
    simp

/-- The crossing operator commutes with site scalars. -/
private theorem action_scalar (t : Fin m → ℕ) (u : SiteSeries n) (p : SitePoly n)
    (g : MvPolynomial (Fin n) (MovePolynomial m)) :
    action t u (promote p * g) = (p : SiteSeries n) * action t u g := by
  change u * residueSeries _ (_ * up (promote p * g)) = up p * (u * _)
  rw [map_mul, mul_left_comm (carry n t), extract_mul]
  ac_rfl

/-- Symmetry of both pieces of the core transfers to symmetry of extraction. -/
private theorem action_swap (t : Fin m → ℕ) (u : SiteSeries n) (e : Equiv.Perm (Fin n))
    (hu : MvPowerSeries.rename e u = u) (hc : MvPowerSeries.rename e (carry n t) = carry n t)
    (g : MvPolynomial (Fin n) (MovePolynomial m)) :
    action t u (MvPolynomial.rename e g) = MvPowerSeries.rename e (action t u g) := by
  change u * residueSeries _ (_ * up _) = MvPowerSeries.rename e (u * residueSeries _ _)
  rw [map_mul, hu, ← extract_rename, map_mul, hc]
  simp only [up, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPowerSeries.rename_coe]

/-- The initial input splits into the active numerator times the scalar site factors. -/
private theorem seed_input (t : Fin m → ℕ) (r : Fin n) :
    let z : Fin n := ⟨0, Nat.zero_lt_of_lt r.isLt⟩
    chainInput r (fun h => MvPolynomial.C (vVar n h)) (seed n t) =
      promote (atSite z (P (n - 1 - (active n t).card)) * chainInput r (vVar n) 1) *
      (sprouts n t).eval₂ MvPolynomial.C (MvPolynomial.X z) := by
  dsimp only
  simp only [chainInput, rootTail, seed, promote, atSite, map_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_one, one_mul, map_prod, map_sub, map_one, MvPolynomial.map_C,
    MvPolynomial.map_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map,
    Polynomial.hom_eval₂, MvPolynomial.map_comp_C]
  ac_rfl

/-- The cleared chain denominator over the auxiliary ring is scalar. -/
private theorem promote_denominator (r : Fin n) :
    promote (m := m) (chainDenominator r (vVar n)) =
      chainDenominator r (fun h => MvPolynomial.C (vVar n h)) := by
  simp [promote, chainDenominator, rootTail]

/-- All crossed rates are nonzero in the polynomial weight ring. -/
private theorem rates_ne_zero (r : ℕ) (h : Fin n) :
    (∏ p ∈ Finset.Icc 1 r, particleRate n p (h.val + 1)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p _ hp
  have hh := congrArg (MvPolynomial.eval (fun _ : ℕ ⊕ ℕ => (1 : ℤ))) hp
  norm_num [particleRate, jumpRate, xVar, uVar] at hh

/-- Appending one legal move preserves the spectral coefficient formula. -/
theorem spectralSplice (v : Equiv.Perm (Fin n)) (t : Fin m → ℕ) (hs : Fin m → Fin n)
    (r : Fin n) (hr : 0 < r.val) (hrn : r.val ≤ n - 2) (hv : FixesPrefix r.val v)
    (hlast : (v.symm r).val + 1 < n) (ht : ∀ i, r.val ≤ t i ∧ t i < n)
    {ψ : Equiv.Perm (Fin n) → WeightPoly} {G : Equiv.Perm (Fin n) → SitePoly n}
    (hG : IsSpectralFamily ψ G)
    (ih : (G v : SiteSeries n) = MvPowerSeries.C (eta v) * spectralRhs v t hs) :
    let h := v ⟨n - 1, by omega⟩
    (G (move r.val v) : SiteSeries n) = MvPowerSeries.C (eta (move r.val v)) *
      spectralRhs (move r.val v) (snoc t r.val) (snoc hs h) := by
  let h := v ⟨n - 1, by omega⟩
  let z : Fin n := ⟨0, by omega⟩
  let U := outside v t hs r.val
  let u := (MvPowerSeries.C (eta v) : SiteSeries n) * up U
  let b := residueBounds n t
  let a : ℕ → MovePolynomial m := fun h => MvPolynomial.C (vVar n h)
  let g := chainInput r a (seed n t)
  let A := atSite z (P (n - 1 - (active n t).card))
  let N := chainInput r (vVar n) 1
  let M := chainDenominator r (vVar n)
  let Y := (sprouts n t).eval₂ MvPolynomial.C (MvPolynomial.X z)
  let F := ddRhs n r.val a (seed n t)
  let T := frame r.val 0 h
  let V := frame r.val r.val h
  let rates := ∏ p ∈ Finset.Icc 1 r.val, particleRate n p (h.val + 1)
  obtain ⟨hold, hnew, hU⟩ := outsideEndpoints v t hs r hr hv ht
  change MvPolynomial.rename (finRotate n) (siteFactors v t hs) = U * T * A * N at hold
  change siteFactors (move r.val v) (snoc t r.val) (snoc hs h) = U * V * M at hnew
  obtain ⟨hrot, hcarry⟩ := rotateIntegrand t r hr ht
  change MvPowerSeries.rename (finRotate n) (spectralIntegrand n t) = carry n t * up Y at hrot
  have hstart : up (G ((finRotate n).symm.trans v)) = up T * action t u g := by
    rw [hG.rotate]
    change (↑(MvPolynomial.rename (finRotate n) (G v)) : SiteSeries n) = _
    rw [← MvPowerSeries.rename_coe, ih]
    simp only [spectralRhs, map_mul, MvPowerSeries.rename_C, MvPowerSeries.rename_coe,
      ← extract_rename, hrot, hold]
    change _ = up T * (u * residueSeries b (carry n t * up g))
    have hg : g = promote (A * N) * Y := seed_input t r
    rw [hg, map_mul, mul_left_comm (carry n t), extract_mul, map_mul]
    dsimp only [u, up, b, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
    simp only [MvPolynomial.coe_mul]
    ring
  have htrans := transport v r hr hv hG (action t u) (action_scalar t u) (fun i j hij hj g =>
    action_swap t u _ (by simp [u, U, up, MvPowerSeries.rename_coe, hU i j hij hj])
      (hcarry i j hij hj) g) g hstart
  obtain ⟨hf, hins⟩ := insertColumn t r hr ht
  have hdd : up (chainDD r.val g) = up (promote M) * F := by
    rw [show promote (m := m) M = chainDenominator r a from promote_denominator r]
    exact DividedDifference.chainDD_residue r a _ hf
  change MvPowerSeries.C rates * up (G (move r.val v)) =
    up V * (u * residueSeries b (carry n t * up (chainDD r.val g))) at htrans
  rw [hdd, mul_left_comm (carry n t), extract_mul] at htrans
  change residueSeries b (carry n t * F) = _ at hins
  rw [hins] at htrans
  have he : eta v = eta (move r.val v) * rates := eta_move hr hrn hv hlast
  have hne : (MvPowerSeries.C rates : SiteSeries n) ≠ 0 :=
    fun hz => rates_ne_zero r.val h (by simpa using congrArg MvPowerSeries.constantCoeff hz)
  apply mul_left_cancel₀ hne
  change MvPowerSeries.C rates * up (G (move r.val v)) = _
  rw [htrans]
  dsimp only [u, spectralRhs]
  rw [hnew, he, map_mul]
  simp only [MvPolynomial.coe_mul, up, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  ring

end TasepSchubert.SpectralProof
