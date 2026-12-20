/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.SiteEffective
public import TasepSchubert.Proof.Tower.GeometricMoment
import TasepSchubert.Proof.Geometry.IncidenceChern
import StacksFrontier.AlgebraicGeometry.Chow.FirstChernClassTensor
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

/-!
# The site quotient and the fixed second flag

With the second flag fixed, the ambient `V_c` is trivial. Whitney therefore makes the
Chern series of its quotient by `W_q` the inverse Chern series of the flag prefix. This
is the geometric interpretation of the site's reciprocal series in Section 6.1.
-/

public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Chow Tower Bridge
open Stacks.Chow (fieldChowSituation)

variable {Y : Scheme} [IsNoetherian Y] (t : Y ⟶ FlagInputs.Point) [LocallyOfFiniteType t]

omit [AlgebraicGeometry.IsNoetherian Y] in
private theorem freeRank (r : ℕ) :
    HasRank (SheafOfModules.free (R := Y.ringCatSheaf) (Fin r)) r :=
  ⟨(SheafOfModules.free.generatingSections _).localGeneratorsData, inferInstance,
    fun _ => ⟨Equiv.refl _⟩⟩

/-- The divisor operator of a trivial line vanishes, by tensor additivity and the unit law. -/
theorem firstChernTotal_trivial {L : Y.Modules} (e : L ≅ SheafOfModules.unit Y.ringCatSheaf)
    [Invertible L] : firstChernTotal (fieldChowSituation ℂ) t L = 0 := by
  let D := fieldChowSituation ℂ
  let U := SheafOfModules.unit Y.ringCatSheaf
  have hU : Invertible U := inferInstanceAs (Invertible (SheafOfModules.unit Y.ringCatSheaf))
  have h := firstChernTotal_tensor D t U U
  let i : Scheme.Modules.tensorObj U U ≅ U := Stacks.Chow.tensorObjUnitIso Y U
  have hU1 := (hasRank_iff U 1).mpr
    (Stacks.ModuleDescent.isFiniteLocallyFreeOfRank_one_of_isInvertible Y U hU)
  let := invertible_of_hasRank (hasRank_of_iso i.symm hU1)
  have hi := firstChernTotal_line_iso ℂ t (L := Scheme.Modules.tensorObj U U) (M := U) i
  have he := firstChernTotal_line_iso ℂ t e
  exact he.trans (add_left_cancel ((h.symm.trans hi).trans (add_zero _).symm))

/-- The total Chern series of a finite trivial bundle is one, in all ranks. -/
theorem bundleChernSeries_trivial {r : ℕ} {E : Y.Modules} (hE : HasRank E r)
    (e : E ≅ SheafOfModules.free (Fin r)) : bundleChernSeries ℂ t E r hE = 1 := by
  induction r generalizing E with
  | zero => exact bundleChernSeries_rank_zero ℂ t E hE
  | succ r ih =>
    let A : Y.Modules := SheafOfModules.free (Fin r)
    let L : Y.Modules := SheafOfModules.free (Fin 1)
    let i : A ⊞ L ≅ E := biprod.isoCoprod A L ≪≫ SheafOfModules.freeSumIso _ _ ≪≫
      (SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).mapIso finSumFinEquiv.toIso ≪≫ e.symm
    let S := ShortComplex.mk (biprod.inl ≫ i.hom) (i.inv ≫ biprod.snd)
      (by simp : (biprod.inl ≫ i.hom) ≫ (i.inv ≫ biprod.snd) = 0)
    let S₀ := ShortComplex.mk (biprod.inl : A ⟶ A ⊞ L) biprod.snd (by simp)
    let d : S₀ ≅ S := ShortComplex.isoMk (Iso.refl _) i (Iso.refl _) (by simp [S₀, S])
      (by simp [S₀, S])
    have hs : S.ShortExact := ((ShortComplex.Splitting.ofHasBinaryBiproduct A L).ofIso d).shortExact
    have hw := bundleChernSeries_whitney ℂ t S hs (freeRank r) hE (freeRank 1)
    change _ = bundleChernSeries ℂ t A r _ * bundleChernSeries ℂ t L 1 _ at hw
    let := invertible_of_hasRank (freeRank (Y := Y) 1)
    have hL : L ≅ SheafOfModules.unit Y.ringCatSheaf := coproductUniqueIso _
    rw [hw, ih (freeRank r) (Iso.refl _), bundleChernSeries_line,
      firstChernTotal_trivial t hL, neg_zero, map_zero, zero_mul, sub_zero, mul_one]

/-- For a quotient of a trivial site ambient, the formal complete series in the dual
roots of the subflag equals the actual Chern series of the quotient bundle. -/
theorem siteQuotient_chernSeries {R : Type*} [CommRing R]
    (φ : R →+* AddMonoid.End (Chow.Group Y)) {q v r : ℕ} (F : MomentFiltration Y q)
    (z : Fin q → R) (hz : ∀ i, letI := invertible_of_hasRank (F.lineRank i)
      φ (z i) = -firstChernTotal (fieldChowSituation ℂ) t (F.line i))
    {V Q : Y.Modules} (hV : HasRank V v) (hQ : HasRank Q r) (e : V ≅ SheafOfModules.free (Fin v))
    (a : F.obj (Fin.last q) ⟶ V) (b : V ⟶ Q) (w : a ≫ b = 0)
    (h : (ShortComplex.mk a b w).ShortExact) :
    bundleChernSeries ℂ t Q r hQ = PowerSeries.map φ (completeSeries z) := by
  let C := ∏ i, chernFactor (z i)
  let D := completeSeries z
  have hCD : D * C = 1 := by rw [mul_comm]; exact prod_chernFactor_mul_completeSeries z
  have h' := bundleChernSeries_whitney ℂ t (ShortComplex.mk a b w) h (F.rank _) hV hQ
  change bundleChernSeries ℂ t V v hV = bundleChernSeries ℂ t (F.obj (Fin.last q)) q _ * _ at h'
  rw [bundleChernSeries_trivial t hV e, bundleChernSeries_filtration ℂ t φ F z hz] at h'
  calc
    _ = (PowerSeries.map φ (D * C)) * bundleChernSeries ℂ t Q r hQ := by
      rw [hCD, map_one, one_mul]
    _ = _ := by rw [map_mul, mul_assoc, ← h', mul_one]

end TasepSchubert.Geometry
