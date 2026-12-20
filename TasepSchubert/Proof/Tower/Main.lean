/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Inputs
public import TasepSchubert.Proof.Tower.TowerAssembly
import TasepSchubert.Proof.Tower.EmptyFormula
import TasepSchubert.Proof.Tower.ProjectionProperties

/-!
# Lemma 4.2: integration over the incidence tower

Build the representing tower by successive line choices in the moving quotients. On this
same tower, the projective stage calculation and its descending iteration give the residue
on each Chow coefficient.
-/

public section

namespace TasepSchubert

open AlgebraicGeometry CategoryTheory Chow Tower Bridge
open Stacks.Chow (fieldChowSituation)

/-- The incidence variety is a projective bundle tower and its pushforward is the simultaneous
residue, for every valid extraction schedule and every polynomial with Chow coefficients. -/
theorem lem_tower : ∀ {n m : ℕ} (_hn : 3 ≤ n) (A : ExtractionData n m) (hA : A.Valid)
    {S : Scheme} [IsNoetherian S] (s : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth s] [IsSeparated s]
    {E : S.Modules} (F : BundleFlag E (n - 1)) (_hF : IsIso (F.incl (Fin.last (n - 1)))),
    ∃ (Y : Scheme) (_ : IsNoetherian Y) (p : Y ⟶ S) (_ : IsProper p)
      (W : BundleFlag ((Scheme.Modules.pullback p).obj (shiftBundle E m)) m)
      (L : Fin m → Y.Modules) (M : Fin (n - 1) → S.Modules)
      (c : Fin m → AddMonoid.End (Chow.Group Y))
      (u : Fin (n - 1) → AddMonoid.End (Chow.Group S))
      (pull : Chow.Group S →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group S),
      IsIncidenceFlagScheme A hA F p W ∧
      IsProjectiveTower p (List.ofFn fun j => A.b j - A.d j) ∧
      IsLineQuotientFamily W L ∧ IsLineQuotientFamily F M ∧
      (∀ j, IsFirstChernOperator (L j) (c j)) ∧
      (∀ k, IsFirstChernOperator (M k) (u k)) ∧
      IsIntegralPreimagePullback p pull ∧ IsProperPushforwardOperator s p push ∧
      ∀ g : (Fin m →₀ ℕ) →₀ Chow.Group S,
        push (g.sum fun a ξ => (orderedPowers (fun j => -c j) a) (pull ξ)) =
          g.sum fun a ξ => evalOperators (fun k => -u k) (towerResidue A hA a) ξ := by
  intro n m _ A hA S _ s _ _ E F hF
  classical
  let := hF
  have hEr : HasRank E (n - 1) := hasRank_of_iso (asIso (F.incl (Fin.last _))) (F.rank _)
  have hE : IsVectorBundle E := (isVectorBundle_iff _).mpr
    (finLocFree_of_rank ((hasRank_iff E _).mp hEr))
  let step j (D : IncidenceStage A hA F j.castSucc) :=
    (nonempty_incidenceExtension A hA F hE j D).some
  let Y (k : Fin (m + 1)) := (buildStages hF step k).space
  let D : StagePushData A hA Y F := stagesPushData hF step
  have hproper (k : Fin (m + 1)) : IsProper (D.toBase k) := D.proper_toBase k
  have hN (k : Fin (m + 1)) : IsNoetherian (Y k) := by
    let : IsNoetherian (Y 0) := inferInstanceAs (IsNoetherian S)
    exact isNoetherian_of_proper (D.toBase k)
  let t : Y 0 ⟶ (fieldChowSituation ℂ).S := s
  have : LocallyOfFiniteType t := inferInstanceAs (LocallyOfFiniteType s)
  let k := Fin.last m
  have := hproper k
  let L : Fin m → (Y k).Modules := D.line k
  have hL : IsLineQuotientFamily (D.flag k) L := D.line_quotient k
  obtain ⟨M, u, hM, hu⟩ := exists_flag_roots s F
  have hr (j : Fin m) : HasRank (L j) 1 := (bundleFlag_line_step _ hL j).1
  let hi (j : Fin m) := invertible_of_hasRank (hr j)
  let c (j : Fin m) := firstChernTotal (fieldChowSituation ℂ) (D.toBase k ≫ t) (L j)
  have hc (j : Fin m) : IsFirstChernOperator (L j) (c j) :=
    isFirstChernOperator_firstChernTotal ℂ (D.toBase k ≫ t) (L j) (hr j)
  exact ⟨Y k, hN k, D.toBase k, hproper k, D.flag k, L, M, c, u, D.up t k, D.down t k,
    buildStages_full hF step, buildStages_projectiveTower hF step k, hL, hM, hc, hu,
    D.up_spec t k, D.down_spec t k, D.polynomial_push t M hM c u hc hu⟩

end TasepSchubert
