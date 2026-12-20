/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Definitions
public import TasepSchubert.Defs.Inputs
public import TasepSchubert.Proof.Tower.InitialStage
import TasepSchubert.Bridge.FirstChernOperator
import TasepSchubert.Proof.Chow.TowerOperators
import TasepSchubert.Proof.Tower.GeometricMoment
import TasepSchubert.Proof.Tower.IteratedResidue

/-!
# The empty incidence tower and its residue

When no line is chosen, the universal flag contains only the zero bundle. Both the projection
and the pushforward are identities. The difference product is empty, so the residue acts as
the identity on each coefficient of the given polynomial.
-/

public noncomputable section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow Bridge
open Stacks.Chow (fieldChowSituation)

universe u

/-- Choose the successive quotient lines and their divisor operators for a flag. -/
theorem exists_flag_roots {K : Type u} [Field K] {S : Scheme.{u}} [IsNoetherian S]
    (s : S ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s] {V : S.Modules} {r : ℕ}
    (F : BundleFlag V r) :
    ∃ (M : Fin r → S.Modules) (u : Fin r → AddMonoid.End (Chow.Group S)),
      IsLineQuotientFamily F M ∧ ∀ k, IsFirstChernOperator (M k) (u k) := by
  classical
  let a (i : Fin r) := (F.nested i.castSucc i.succ (Nat.le_succ i.val)).choose
  let M (i : Fin r) := Limits.cokernel (a i)
  have hM : IsLineQuotientFamily F M := fun i =>
    ⟨a i, (F.nested i.castSucc i.succ (Nat.le_succ i.val)).choose_spec, ⟨Iso.refl _⟩⟩
  have hr (k : Fin r) : HasRank (M k) 1 := (bundleFlag_line_step F hM k).1
  have hinv (k : Fin r) : Invertible (M k) := invertible_of_hasRank (hr k)
  exact ⟨M, fun k => firstChernTotal (fieldChowSituation K) s (M k), hM,
    fun k => isFirstChernOperator_firstChernTotal K s (M k) (hr k)⟩

/-- Lemma 4.2 for the empty tower, that is, with zero moves. -/
theorem tower_nil (n : ℕ) : ∀ (_hn : 3 ≤ n) (A : ExtractionData n 0) (hA : A.Valid)
    {S : Scheme} [IsNoetherian S] (s : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth s] [IsSeparated s]
    {E : S.Modules} (F : BundleFlag E (n - 1)) (_hF : IsIso (F.incl (Fin.last (n - 1)))),
      ∃ (Y : Scheme) (_ : IsNoetherian Y) (p : Y ⟶ S) (_ : IsProper p)
      (W : BundleFlag ((Scheme.Modules.pullback p).obj (shiftBundle E 0)) 0)
      (L : Fin 0 → Y.Modules) (M : Fin (n - 1) → S.Modules)
      (c : Fin 0 → AddMonoid.End (Chow.Group Y))
      (u : Fin (n - 1) → AddMonoid.End (Chow.Group S))
      (pull : Chow.Group S →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group S),
      IsIncidenceFlagScheme A hA F p W ∧
      IsProjectiveTower p (List.ofFn fun j => A.b j - A.d j) ∧
      IsLineQuotientFamily W L ∧ IsLineQuotientFamily F M ∧
      (∀ j, IsFirstChernOperator (L j) (c j)) ∧
      (∀ k, IsFirstChernOperator (M k) (u k)) ∧
      IsIntegralPreimagePullback p pull ∧ IsProperPushforwardOperator s p push ∧
      ∀ g : (Fin 0 →₀ ℕ) →₀ Chow.Group S,
      push (g.sum fun a ξ => (orderedPowers (fun j => -c j) a) (pull ξ)) =
      g.sum fun a ξ => evalOperators (fun k => -u k) (towerResidue A hA a) ξ := by
  intro _ A hA S _ s _ _ E F hF
  classical
  let W := initialStageFlag F hF 0
  obtain ⟨M, u, hM, hu⟩ := exists_flag_roots s F
  refine ⟨S, inferInstance, 𝟙 S, inferInstance, W, Fin.elim0, M, Fin.elim0, u,
    AddMonoidHom.id _, AddMonoidHom.id _, isIncidenceFlagScheme_empty A hA F hF,
    ?_, fun i => Fin.elim0 i, hM, fun i => Fin.elim0 i, hu,
    isIntegralPreimagePullback_id S, isProperPushforwardOperator_id s, ?_⟩
  · simpa using IsProjectiveTower.nil (𝟙 S) inferInstance
  · intro g
    change g.sum _ = g.sum _
    apply Finset.sum_congr rfl
    intro a _
    have hd : towerResidue A hA a = 1 := (prefixMoment_all A hA a).symm.trans (prefixMoment_zero ..)
    simp [orderedPowers, hd, evalOperators]

end TasepSchubert.Tower
