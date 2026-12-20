/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.SiteClassIdentity
public import TasepSchubert.Proof.Geometry.IncidenceTopClass

/-!
# Effectivity of the spectral insertion on a tower

Assemble the individual site quotients on the tower. For the coefficient indexed by `γ`,
the tower insertion is the dual top Chern class of the incidence sum times one Chern
convolution per site. This gives the effective class appearing in the one-flag argument.
-/

public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry Chow Tower Bridge FlagInputs CategoryTheory
open Stacks.Chow (fieldChowSituation)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf isFiniteLocallyFreeOfRank_dualSheaf)

/-- Interpret the actual coefficient insertion from the spectral residue on a tower with
its fixed site ambients and quotient bundles. No class equality for the site insertions is
assumed: it follows from their short exact sequences. -/
theorem siteInsertion_effective (hd : ChernDegeneracyInput.{0}) {n m : ℕ}
    (A : ExtractionData n m) (hA : A.Valid) (hp : ∀ c, A.p c ≤ n - 1)
    {Y S : Scheme} [IsNoetherian Y] [IsNoetherian S] [IsIntegral S]
    (s : S ⟶ Point) [LocallyOfFiniteType s] (p : Y ⟶ S) [IsProper p]
    {pull : Chow.Group S →+ Chow.Group Y} {push : Chow.Group Y →+ Chow.Group S}
    (hu : IsIntegralPreimagePullback p pull) (hs : IsProperPushforwardOperator s p push)
    {X V : Y.Modules} (U : BundleFlag X (n - 1)) (W : BundleFlag V m) (hX : IsVectorBundle X)
    (M : Fin (n - 1) → Y.Modules) (hM : IsLineQuotientFamily U M)
    (L : Fin m → Y.Modules) (hL : IsLineQuotientFamily W L)
    (φ : MovePolynomial m →+* AddMonoid.End (Chow.Group Y))
    (hx : ∀ i, letI := invertible_of_hasRank (bundleFlag_line_step U hM i).1
      φ (MvPolynomial.C (xVar (i.val + 1))) =
        -firstChernTotal (fieldChowSituation ℂ) (p ≫ s) (M i))
    (hz : ∀ j, letI := invertible_of_hasRank (bundleFlag_line_step W hL j).1
      φ (MvPolynomial.X j) = -firstChernTotal (fieldChowSituation ℂ) (p ≫ s) (L j))
    (Z Q : Fin n → Y.Modules) (v r : Fin n → ℕ)
    (hZ : ∀ c, HasRank (Z c) (v c)) (hQ : ∀ c, HasRank (Q c) (r c))
    (e : ∀ c, Z c ≅ SheafOfModules.free (Fin (v c)))
    (i : ∀ c, W.obj ⟨A.q c, Nat.lt_succ_of_le (site_q_le A c)⟩ ⟶ Z c)
    (b : ∀ c, Z c ⟶ Q c) (w : ∀ c, i c ≫ b c = 0)
    (hex : ∀ c, (ShortComplex.mk (i c) (b c) (w c)).ShortExact)
    (hg : IsGloballyGenerated (dualSheaf
      (incidenceSum U W hX (incidenceRankIndex A) (Fin.last m) : Y.Modules)))
    (hU : ∀ c, IsGloballyGenerated (dualSheaf (U.obj ⟨A.p c, Nat.lt_succ_of_le (hp c)⟩)))
    (hgQ : ∀ c, IsGloballyGenerated (Q c)) (γ : Fin n →₀ ℕ) :
    IsEffective (push (φ (siteTowerPolynomial A γ) (pull (fundamental S)))) := by
  let t := p ≫ s
  let D := incidenceSumFiltration U W hX _ (incidenceRankIndex_antitone A hA) L hL
  let Uf := MomentFiltration.ofBundleFlag U M hM
  let Wf := MomentFiltration.ofBundleFlag W L hL
  let F c := Uf.take (A.p c) (hp c)
  let E c := dualSheaf ((F c).obj (Fin.last _))
  let hR c : FinLocFreeOfRank (E c) (A.p c) := isFiniteLocallyFreeOfRank_dualSheaf _ (A.p c)
    ((hasRank_iff _ _).mp ((F c).rank (Fin.last (A.p c))))
  let hRQ c := (hasRank_iff _ _).mp (hQ c)
  have he := @effective_spectralPush_coefficient hd Y S _ _ _ s _ p _ pull push hu hs
    (D.obj (Fin.last m)) (D.rank _) (D.hasRank _) hg n E Q A.p r hR hRQ hU hgQ γ
  have hB := incidenceSum_dualTopChern_eq_B A hA t U W hX M hM L hL φ hx hz
  have hsite c := siteClassSeries_coeff_eq t A c (γ c) φ (F c) Wf
    (fun j => hx (j.castLE (hp c))) hz (hZ c) (hQ c) (e c) (i c) (b c) (w c) (hex c)
  rw [siteTowerPolynomial, map_mul, ← hB, ← List.prod_ofFn, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, hsite]
  exact he

end TasepSchubert.Geometry
