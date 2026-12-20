/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Tower.ConstructionIncidence
public import TasepSchubert.Proof.Tower.PartialRepresentation
public import TasepSchubert.Proof.Tower.StagePush
import TasepSchubert.Proof.Tower.ProjectionProperties

/-!
# Assembling the represented incidence tower

Start with the empty flag over the original base. Keep the classifying map and quotient lines
when adjoining a line, so that the tower used to compute the Chow pushforward is the tower
that represents the incidence equations. The base of the assembled family is definitionally
the original scheme.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory Chow Bridge
open CategoryTheory.Limits hiding pullback
open Scheme.Modules (pullback)

variable {n m : ℕ} {S : Scheme} {E : S.Modules} (A : ExtractionData n m) (hA : A.Valid)
  (F : BundleFlag E (n - 1))

/-- The inductive data retained after making the first `k` choices. -/
structure IncidenceStage (k : Fin (m + 1)) where
  /-- Relative scheme of partial flags. -/
  space : Scheme
  /-- Projection to the original base. -/
  proj : space ⟶ S
  /-- Its universal partial flag. -/
  flag : BundleFlag ((pullback proj).obj (shiftBundle E m)) k.val
  /-- Successive line quotients. -/
  line : Fin k.val → space.Modules
  /-- The lines are the actual quotients in the flag. -/
  quotient : IsLineQuotientFamily flag line
  /-- Universal property of the prefix. -/
  represents : RepresentsPartialIncidence A hA F (Nat.le_of_lt_succ k.isLt) proj flag

/-- The identity over `S` representing the empty initial prefix, with no quotient lines. -/
def initialIncidenceStage (hF : IsIso (F.incl (Fin.last (n - 1)))) : IncidenceStage A hA F 0 :=
  ⟨S, 𝟙 S, initialStageFlag F hF m, Fin.elim0, fun i => Fin.elim0 i,
    representsPartialIncidence_zero A hA F hF⟩

/-- A projective extension records a representation of the next prefix, the forgetful
map, the inclusion in the new bound and the tautological realization of its last quotient. -/
structure IncidenceExtension (j : Fin m) (D : IncidenceStage A hA F j.castSucc) where
  /-- The next prefix. -/
  nextStage : IncidenceStage A hA F j.succ
  /-- Forget the new line. -/
  forget : nextStage.space ⟶ D.space
  /-- The new structure map factors through the old one. -/
  factor : forget ≫ D.proj = nextStage.proj
  /-- The previous flag is induced along the forgetful map. -/
  prevLift : IsBundleFlagLift D.flag (truncateBundleFlag nextStage.flag) forget
  /-- The old universal space in the next incidence bound. -/
  old : D.flag.obj (Fin.last j.val) ⟶ stepBound A hA F D.proj D.flag j (Nat.sub_le ..)
  /-- The old space embeds in the bound. -/
  mono : Mono old
  /-- Rank of the bundle whose lines are chosen. -/
  rank : HasRank (cokernel old) (A.b j - A.d j + 1)
  /-- Universal line in that bundle. -/
  taut : nextStage.line (Fin.last j.val) ⟶ (pullback forget).obj (cokernel old)
  /-- The forgetful map represents line subbundles. -/
  projective : IsProjectiveBundleOfLines forget (cokernel old) taut

/-- Make the next incidence choice on the one-step Stacks tower of the dual quotient. -/
theorem nonempty_incidenceExtension (hE : IsVectorBundle E) (j : Fin m)
    (D : IncidenceStage A hA F j.castSucc) : Nonempty (IncidenceExtension A hA F j D) := by
  let b := stepBoundIncl A hA F D.proj D.flag j (Nat.sub_le ..)
  obtain ⟨a, ha⟩ := exists_prev_to_stepBound A hA F D.proj j D.flag D.represents.1
  obtain ⟨hma, hqa, hr⟩ :=
    prev_to_stepBound_properties A hA F D.proj j D.flag D.represents.1 hE a ha
  obtain ⟨hmb, hqb⟩ := stepBound_isSubbundle A hA F D.proj j.isLt.le D.flag D.represents.1 j
    (Nat.sub_le ..) hE
  have hmono : Mono b := hmb
  let Q := cokernel a
  let := (isVectorBundle_iff Q).mp hqa
  let G := Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf Q
  have hG : FinLocFree G := Stacks.AlgebraicGeometry.ReflexiveModules.isFiniteLocallyFree_dualSheaf
    Q inferInstance
  let P := (Stacks.FlagTower.tower 1 G).1
  let p : P ⟶ D.space := Stacks.Chow.bundleProj G
  let L := Stacks.AlgebraicGeometry.ReflexiveModules.dualSheaf (Stacks.Chow.bundleTwist G)
  let t : L ⟶ (pullback p).obj Q := lineIncl Q
  have hP : IsProjectiveBundleOfLines p Q t := isProjectiveBundleOfLines_towerOne Q
  obtain ⟨U, hU⟩ := exists_stepFlag D.flag p a b t ha hqa hqb hP.2.1
  let M : Fin (j.val + 1) → P.Modules := Fin.snoc (fun i => (pullback p).obj (D.line i)) L
  have hM : IsLineQuotientFamily U M :=
    IsStepFlag.lineQuotientFamily D.flag p a b t hU D.line D.quotient
  have hL : M (Fin.last j.val) = L := Fin.snoc_last ..
  have hrep := @representsPartialIncidence_step n m j.val S D.space P E A hA F D.proj D.flag p
    j.isLt hmb a hma ha hqa hqb L t hP D.represents U hU
  have hl : ∃ t' : M (Fin.last j.val) ⟶ (pullback p).obj Q,
      IsProjectiveBundleOfLines p Q t' := by
    rw [hL]
    exact ⟨t, hP⟩
  obtain ⟨t', ht'⟩ := hl
  exact ⟨⟨⟨P, p ≫ D.proj, U, M, hM, hrep⟩, p, rfl,
    hU.prefix_lift, a, hma, hr, t', ht'⟩⟩

section Chain

variable {A hA F}
variable (hF : IsIso (F.incl (Fin.last (n - 1))))
  (next : ∀ j, (D : IncidenceStage A hA F j.castSucc) → IncidenceExtension A hA F j D)

/-- Successive extensions with the fixed initial stage, indexed by the number of choices. -/
def buildStages : (k : Fin (m + 1)) → IncidenceStage A hA F k :=
  Fin.induction (initialIncidenceStage A hA F hF) (fun j D => (next j D).nextStage)

/-- Package the universal stages and their projection maps for the Chow iteration. -/
def stagesPushData : StagePushData A hA (fun k => (buildStages hF next k).space) F where
  toBase k := (buildStages hF next k).proj
  toBase_zero := rfl
  step j := (next j (buildStages hF next j.castSucc)).forget
  comp_toBase j := (next j (buildStages hF next j.castSucc)).factor
  flag k := (buildStages hF next k).flag
  line k := (buildStages hF next k).line
  line_quotient k := (buildStages hF next k).quotient
  prefix_lift j := (next j (buildStages hF next j.castSucc)).prevLift
  oldIncl j := (next j (buildStages hF next j.castSucc)).old
  oldIncl_mono j := (next j (buildStages hF next j.castSucc)).mono
  quotient_rank j := (next j (buildStages hF next j.castSucc)).rank
  tautological j := (next j (buildStages hF next j.castSucc)).taut
  projective j := (next j (buildStages hF next j.castSucc)).projective

/-- At stage `k` the successive fibre dimensions are the first `k` values of `b_j - d_j`. -/
theorem buildStages_projectiveTower (k : Fin (m + 1)) :
    IsProjectiveTower (buildStages hF next k).proj (List.ofFn fun i : Fin k.val =>
      A.b (i.castLE (Nat.le_of_lt_succ k.isLt)) - A.d (i.castLE (Nat.le_of_lt_succ k.isLt))) := by
  induction k using Fin.induction with
  | zero => exact IsProjectiveTower.nil (𝟙 S) inferInstance
  | succ j ih =>
    let e := next j (buildStages hF next j.castSucc)
    have h := IsProjectiveTower.step e.forget _ _ e.taut e.rank e.projective ih
    rw [e.factor] at h
    rw [List.ofFn_succ', List.concat_eq_append]
    exact h

/-- The final scheme is the scheme of flags in the original incidence problem. -/
theorem buildStages_full : IsIncidenceFlagScheme A hA F (buildStages hF next (Fin.last m)).proj
    (buildStages hF next (Fin.last m)).flag :=
  (buildStages hF next (Fin.last m)).represents.full A hA F

end Chain

end TasepSchubert.Tower
