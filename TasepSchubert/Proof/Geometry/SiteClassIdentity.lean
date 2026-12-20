/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.SiteChern
public import TasepSchubert.Proof.Geometry.SiteResidue
import TasepSchubert.Bridge.ChernFamilyComparison
import TasepSchubert.Bridge.ChernTwists

/-!
# The two Chern series at a site

Section 6.1 identifies `P_(p_c)` with the Chern series of the dual row prefix and the
reciprocal geometric factors with that of the quotient by `W_(q_c)`. Multiplying these
identities identifies the coefficient for a fixed number of marks at the site.
-/

public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow Tower Bridge MvPolynomial
open Stacks.Chow (fieldChowSituation)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf isFiniteLocallyFreeOfRank_dualSheaf)

variable {Y : Scheme} [IsNoetherian Y] (s : Y ⟶ FlagInputs.Point) [LocallyOfFiniteType s]

/-- Whitney for a row flag after dualization changes the sign of each root factor. -/
theorem dualFlag_chernSeries {R : Type*} [CommRing R]
    (φ : R →+* AddMonoid.End (Chow.Group Y)) {r : ℕ} (F : MomentFiltration Y r)
    (x : Fin r → R) (hx : ∀ i, letI := invertible_of_hasRank (F.lineRank i)
      φ (x i) = -firstChernTotal (fieldChowSituation ℂ) s (F.line i)) :
    let E := F.obj (Fin.last r)
    let hr := (hasRank_iff (dualSheaf E) r).mpr
      (isFiniteLocallyFreeOfRank_dualSheaf _ r ((hasRank_iff _ r).mp (F.rank _)))
    bundleChernSeries ℂ s (dualSheaf E) r hr =
      PowerSeries.map φ (∏ i, (1 + PowerSeries.C (x i) * PowerSeries.X)) := by
  let E := F.obj (Fin.last r)
  let : FinLocFreeOfRank E r := (hasRank_iff _ _).mp (F.rank (Fin.last r))
  let := isFiniteLocallyFreeOfRank_dualSheaf E r (inferInstance : FinLocFreeOfRank E r)
  let C := fieldChowSituation ℂ
  let P := ∏ i, chernFactor (x i)
  have h₁ : PowerSeries.rescale (-1 : R) P =
      ∏ i, (1 + PowerSeries.C (x i) * PowerSeries.X) := by
    have hC (a : R) : PowerSeries.rescale (-1 : R) (PowerSeries.C a) = PowerSeries.C a := by
      ext1 k
      cases k <;> simp [PowerSeries.coeff_rescale]
    simp [P, chernFactor, hC]
  rw [← h₁]
  ext1 i
  have h₂ := congrArg (PowerSeries.coeff i) (bundleChernSeries_filtration ℂ s φ F x hx)
  simp only [bundleChernSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map] at h₂ ⊢
  change chernTotal C s E r i = φ (PowerSeries.coeff i P) at h₂
  change chernTotal C s (dualSheaf E) r i = φ (PowerSeries.coeff i (PowerSeries.rescale _ P))
  rw [chernTotal_dual, h₂, PowerSeries.coeff_rescale, map_mul, map_pow, map_neg, map_one]
  simp [zsmul_eq_mul]

/-- A site's actual Chern operators agree with the site's formal polynomial coefficient.
The inclusion and projection are maps of bundles; the ambient is a finite trivial bundle. -/
theorem siteClassSeries_coeff_eq {n m : ℕ} (A : ExtractionData n m) (c : Fin n) (d : ℕ)
    (φ : MovePolynomial m →+* AddMonoid.End (Chow.Group Y)) (U : MomentFiltration Y (A.p c))
    (W : MomentFiltration Y m)
    (hx : ∀ i, letI := invertible_of_hasRank (U.lineRank i)
      φ (MvPolynomial.C (xVar (i.val + 1))) =
        -firstChernTotal (fieldChowSituation ℂ) s (U.line i))
    (hz : ∀ i, letI := invertible_of_hasRank (W.lineRank i)
      φ (MvPolynomial.X i) = -firstChernTotal (fieldChowSituation ℂ) s (W.line i))
    {V Q : Y.Modules} {v r : ℕ} (hV : HasRank V v) (hQ : HasRank Q r)
    (e : V ≅ SheafOfModules.free (Fin v))
    (a : W.obj ⟨A.q c, Nat.lt_succ_of_le (site_q_le A c)⟩ ⟶ V) (b : V ⟶ Q)
    (w : a ≫ b = 0) (h : (ShortComplex.mk a b w).ShortExact) :
    let E := U.obj (Fin.last (A.p c))
    letI := (hasRank_iff Q r).mp hQ
    letI := isFiniteLocallyFreeOfRank_dualSheaf E (A.p c) ((hasRank_iff _ _).mp (U.rank _))
    φ ((siteClassSeries A c).coeff d) = siteChernCoefficient
      (chernTotal (fieldChowSituation ℂ) s (dualSheaf E) (A.p c))
      (chernTotal (fieldChowSituation ℂ) s Q r) d := by
  let q := W.take (A.q c) (site_q_le A c)
  have hQ' := siteQuotient_chernSeries s φ q (fun i => MvPolynomial.X (i.castLE (site_q_le A c)))
    (fun i => hz _) hV hQ e a b w h
  have hU := dualFlag_chernSeries s φ U (fun i => MvPolynomial.C (xVar (i.val + 1))) hx
  have hr : PowerSeries.map (MvPolynomial.C : WeightPoly →+* MovePolynomial m)
      (P (A.p c) : PowerSeries WeightPoly) =
      ∏ i : Fin (A.p c),
        (1 + PowerSeries.C (MvPolynomial.C (xVar (i.val + 1))) * PowerSeries.X) := by
    rw [Fin.prod_univ_eq_prod_range (fun i => 1 +
      PowerSeries.C (MvPolynomial.C (xVar (i + 1)) : MovePolynomial m) * PowerSeries.X)]
    simp only [P, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, map_add, map_one,
      map_mul]
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  dsimp only
  rw [← coeff_mul_siteChernSeries]
  change (PowerSeries.map φ (siteClassSeries A c)).coeff d = _
  rw [siteClassSeries, map_mul, hr, ← hU]
  exact congrArg (PowerSeries.coeff d) (congrArg (_ * ·) hQ'.symm)

end TasepSchubert.Geometry
