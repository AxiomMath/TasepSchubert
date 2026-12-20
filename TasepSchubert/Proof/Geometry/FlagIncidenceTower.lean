/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Geometry.FlagModels
public import TasepSchubert.Proof.Tower.Main
import TasepSchubert.Proof.Tower.StepBundles
import TasepSchubert.Proof.Tower.GeometricMoment
import TasepSchubert.Bridge.FirstChernOperator

/-!
# The incidence tower over the two varying flags

Cut off the ambient flag at its term of rank `n-1`, without changing the quotient lines.
The base roots in the pushforward formula of Lemma 4.2 are then the prescribed roots of
the second tautological flag, with the dual sign from Section 4.4.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow FlagInputs Bridge Tower
open CategoryTheory.Limits

variable {S : Scheme} {V : S.Modules} {N r : ℕ}

/-- The first `r` terms, in the ambient bundle of rank `r` (not the original ambient). -/
def initialSubflag (F : BundleFlag V N) (hr : r ≤ N) :
    BundleFlag (F.obj ⟨r, by omega⟩) r := by
  let ix (i : Fin (r + 1)) := i.castLE (Nat.succ_le_succ hr)
  let top : Fin (N + 1) := ⟨r, by omega⟩
  have le (i : Fin (r + 1)) : ix i ≤ top := Nat.le_of_lt_succ i.isLt
  let a (i : Fin (r + 1)) := (F.nested (ix i) top (le i)).choose
  have eqn i : a i ≫ F.incl top = F.incl (ix i) := (F.nested _ _ (le i)).choose_spec
  have := F.mono top
  have ma (i : Fin (r + 1)) : Mono (a i) := by
    have := F.mono (ix i)
    exact mono_of_mono_fac (eqn i)
  refine { obj := fun i => F.obj (ix i), incl := a, mono := ma, rank := fun i => F.rank (ix i),
           quotientBundle := fun i => ?_, nested := fun i j hij => ?_ }
  · exact vectorBundle_cokernel_of_subbundle_factor (a i) (F.incl top)
      ((eqn i).symm ▸ F.quotientBundle (ix i)) (F.quotientBundle _)
  · obtain ⟨k, hk⟩ := F.nested (ix i) (ix j) hij
    exact ⟨k, (cancel_mono (F.incl top)).mp (by rw [Category.assoc, eqn, eqn, hk])⟩

/-- Each prefix inclusion into its truncated ambient agrees with the original inclusion. -/
theorem initialSubflag_incl (F : BundleFlag V N) (hr : r ≤ N) (j : Fin (r + 1)) :
    (initialSubflag F hr).incl j ≫ F.incl ⟨r, by omega⟩ =
      F.incl (j.castLE (Nat.succ_le_succ hr)) :=
  (F.nested _ _ (Nat.le_of_lt_succ j.isLt)).choose_spec

/-- The top of the truncated flag is the whole new ambient bundle. -/
theorem isIso_initialSubflag_last (F : BundleFlag V N) (hr : r ≤ N) :
    IsIso ((initialSubflag F hr).incl (Fin.last r)) := by
  let k : Fin (N + 1) := ⟨r, by omega⟩
  have := F.mono k
  have h : (initialSubflag F hr).incl (Fin.last r) = 𝟙 (F.obj k) :=
    (cancel_mono (F.incl k)).mp ((initialSubflag_incl F hr _).trans (Category.id_comp _).symm)
  exact h.symm ▸ (Iso.refl (F.obj k)).isIso_hom

/-- The line quotients of a truncated flag are the same prefix of the old line quotients. -/
theorem initialSubflag_lines (F : BundleFlag V N) (hr : r ≤ N) {L : Fin N → S.Modules}
    (hL : IsLineQuotientFamily F L) :
    IsLineQuotientFamily (initialSubflag F hr) (fun i => L (i.castLE hr)) := by
  intro i
  obtain ⟨a, ha, he⟩ := hL (i.castLE hr)
  let k : Fin (N + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have := F.mono k
  refine ⟨a, (cancel_mono (F.incl k)).mp ?_, he⟩
  exact (Category.assoc a _ _).trans ((congrArg (a ≫ ·) (initialSubflag_incl F hr i.succ)).trans
    (ha.trans (initialSubflag_incl F hr i.castSucc).symm))

private theorem lineRoots_unique [IsNoetherian S] (s : S ⟶ Point) [LocallyOfFiniteType s]
    (F : BundleFlag V r) {M L : Fin r → S.Modules} (hM : IsLineQuotientFamily F M)
    (hL : IsLineQuotientFamily F L) {c d : Fin r → AddMonoid.End (Chow.Group S)}
    (hc : ∀ i, IsFirstChernOperator (M i) (c i)) (hd : ∀ i, IsFirstChernOperator (L i) (d i))
    (i : Fin r) : c i = d i := by
  obtain ⟨a, ha, ⟨ea⟩⟩ := hM i
  obtain ⟨b, hb, ⟨eb⟩⟩ := hL i
  have := F.mono i.succ
  obtain rfl : a = b := (cancel_mono (F.incl i.succ)).mp (ha.trans hb.symm)
  let := invertible_of_hasRank (hc i).1
  let := invertible_of_hasRank (hd i).1
  rw [eq_firstChernTotal ℂ s _ (hc i), eq_firstChernTotal ℂ s _ (hd i)]
  apply firstChernTotal_line_iso ℂ s (ea.symm ≪≫ eb)

/-- Section 4.4's tower, with its pushforward on every Chow coefficient, using exactly the
second tautological alphabet `c true` as the base roots in the residue. -/
theorem twoFlag_incidence_tower {n m : ℕ} (hn : 3 ≤ n) (A : ExtractionData n m) (hA : A.Valid)
    {N : ℕ} (hr : n - 1 ≤ N) (M : Model Bool N)
    (c : Bool → Fin N → AddMonoid.End (Chow.Group M.X)) (hc : IsTautologicalAction M c) :
    letI := M.smooth
    let E := (M.flag true).obj ⟨n - 1, by omega⟩
    let F := initialSubflag (M.flag true) hr
    ∃ (Y : Scheme) (_ : IsNoetherian Y) (p : Y ⟶ M.X) (_ : IsProper p)
      (W : BundleFlag ((Scheme.Modules.pullback p).obj (shiftBundle E m)) m)
      (L : Fin m → Y.Modules) (z : Fin m → AddMonoid.End (Chow.Group Y))
      (pull : Chow.Group M.X →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group M.X),
      IsIncidenceFlagScheme A hA F p W ∧
      IsProjectiveTower p (List.ofFn fun j => A.b j - A.d j) ∧
      IsLineQuotientFamily W L ∧ (∀ j, IsFirstChernOperator (L j) (-z j)) ∧
      IsIntegralPreimagePullback p pull ∧ IsProperPushforwardOperator M.s p push ∧
      ∀ g : (Fin m →₀ ℕ) →₀ Chow.Group M.X,
        push (g.sum fun a ξ => orderedPowers z a (pull ξ)) =
          g.sum fun a ξ => evalOperators (fun i => c true (i.castLE hr))
            (towerResidue A hA a) ξ := by
  have := M.smooth
  have := flagModel_isProper M
  let F := initialSubflag (M.flag true) hr
  obtain ⟨Y, hY, p, hp, W, L, B, d, u, pull, push, hw, ht, hl, hb, hd, hu, hf, hpush, hg⟩ :=
    lem_tower hn A hA M.s F (isIso_initialSubflag_last _ _)
  obtain ⟨D, hD, hcD⟩ := hc
  have hEq (i : Fin (n - 1)) : u i = -c true (i.castLE hr) :=
    lineRoots_unique M.s F hb (initialSubflag_lines _ _ (hD true)) hu (fun j => hcD true _) i
  refine ⟨Y, hY, p, hp, W, L, fun j => -d j, pull, push, hw, ht, hl,
    fun j => by simpa using hd j, hf, hpush, ?_⟩
  simpa only [hEq, neg_neg] using hg

end TasepSchubert.Geometry
