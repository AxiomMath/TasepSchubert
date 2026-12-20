/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Chow
public import TasepSchubert.Defs.FlagInputs
public import TasepSchubert.Defs.MatrixLocus
public import TasepSchubert.Defs.Moves
public import TasepSchubert.Defs.Residue
public import TasepSchubert.Definitions
public import TasepSchubert.Proof.Birational.Canonical
public import TasepSchubert.Proof.Geometry.FixedColumnFlag
public import TasepSchubert.Proof.Geometry.SiteQuotient
public import TasepSchubert.Proof.Geometry.SiteResidue
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Algebra.GroupWithZero.Commute
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Data.Fintype.EquivFin
import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation.Base
import StacksFrontier.AlgebraicGeometry.Reflexive.Basic
import TasepSchubert.Bridge.FirstChern
import TasepSchubert.Bridge.FirstChernOperator
import TasepSchubert.Bridge.ProjectiveLines
import TasepSchubert.Bridge.ProperPushforward
import TasepSchubert.Proof.Chow.ProjectiveLineBundle
import TasepSchubert.Proof.Chow.TowerOperators
import TasepSchubert.Proof.Geometry.EffectiveIncidence
import TasepSchubert.Proof.Geometry.FlagIncidenceTower
import TasepSchubert.Proof.Geometry.FlagModels
import TasepSchubert.Proof.Geometry.FlagPolynomialLift
import TasepSchubert.Proof.Geometry.GeneratedDual
import TasepSchubert.Proof.Geometry.IncidenceAmbient
import TasepSchubert.Proof.Geometry.IncidenceBundle
import TasepSchubert.Proof.Geometry.IncidenceRoots
import TasepSchubert.Proof.Geometry.SiteCard
import TasepSchubert.Proof.Geometry.SiteInsertion
import TasepSchubert.Proof.Tower.ConstructionFlags
import TasepSchubert.Proof.Tower.GeometricMoment
import TasepSchubert.Proof.Tower.Main

/-!
# The one-flag site pushforward

Section 4.5 sets `u = 0`. Only the first tautological flag varies; the flag of `E` is the
fixed coordinate flag, whose roots `u_k` vanish on the base. On the incidence tower of this
flag the site insertion pushes forward to the specialized residue. It is effective as soon
as each `W_(q_c)` is a subbundle of a trivial bundle. At `u = 0` the ambient `V` of the
universal flag is itself trivial, which gives Theorem 2.5's effectiveness step
(`oneFlag_ambientResidue_effective`). The longer version of the paper instead used the
site spaces `V_c` of its Lemma 6.1 (`oneFlag_siteResidue_effective`).
-/

public noncomputable section

namespace TasepSchubert.Geometry

open AlgebraicGeometry CategoryTheory Chow Tower Bridge FlagInputs MvPolynomial MatrixLocus
open CategoryTheory.Limits hiding pullback
open Scheme.Modules (pullback)
open Stacks.Chow (fieldChowSituation)
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)

/-- The tower's column operators vanish because its base quotient lines are trivial. -/
private theorem fixedColumn_operator_zero {S : Scheme} [IsNoetherian S] (s : S ⟶ Point)
    [LocallyOfFiniteType s] {r : ℕ} {M : Fin r → S.Modules}
    (hM : IsLineQuotientFamily (fixedColumnFlag S r) M)
    {u : Fin r → AddMonoid.End (Chow.Group S)} (hu : ∀ i, IsFirstChernOperator (M i) (u i))
    (i : Fin r) : u i = 0 := by
  obtain ⟨hF, hzero⟩ := fixedColumnFlag_roots_zero S s r
  obtain ⟨a, ha, ⟨e⟩⟩ := hM i
  obtain ⟨b, hb, ⟨f⟩⟩ := hF i
  have := (fixedColumnFlag S r).mono i.succ
  obtain rfl : a = b := (cancel_mono _).mp (ha.trans hb.symm)
  let := invertible_of_hasRank (hu i).1
  let := invertible_of_hasRank hzero.1
  rw [eq_firstChernTotal ℂ s _ (hu i), eq_firstChernTotal ℂ s _ hzero]
  exact firstChernTotal_line_iso ℂ s (e.symm ≪≫ f)

/-- The literal one-flag alphabet consists of commuting row roots and zero column roots. -/
private theorem oneFlag_roots_commute {N : ℕ} (F : Model Unit N)
    {c : Unit → Fin N → AddMonoid.End (Chow.Group F.X)} (hc : IsTautologicalAction F c) :
    ∀ i j, Commute (flagRootFamily (fun b => if b then 0 else c ()) i)
      (flagRootFamily (fun b => if b then 0 else c ()) j) := by
  have := F.smooth
  obtain ⟨M, _, hM⟩ := hc
  rintro (i | i) (j | j)
  · change Commute (c () i) (c () j)
    let := invertible_of_hasRank (hM () i).1
    let := invertible_of_hasRank (hM () j).1
    let := (hasRank_iff _ 1).mp (hM () i).1
    let := (hasRank_iff _ 1).mp (hM () j).1
    rw [← neg_neg (c () i), eq_firstChernTotal ℂ F.s _ (hM () i),
      ← neg_neg (c () j), eq_firstChernTotal ℂ F.s _ (hM () j)]
    exact lineRoots_commute ℂ F.s (M () i) (M () j)
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- Form the tower `π : Y → F_N` with only the first flag varying: `E` is trivial with its
fixed coordinate flag, so the classes `u_k` vanish. By Lemma 4.2, `π` pushes the site
insertion forward to the specialized residue. On this same tower the pushed insertion is
effective once each `W_(q_c)` is a subbundle of a trivial bundle `Z_c`. Indeed, then
`Z_c / W_(q_c)`, `A^*` and `U_(p_c)^*` are all quotients of trivial bundles, so Lemma 4.3
and properness of `π` apply. -/
theorem oneFlag_siteTower_push {n N : ℕ} (hn : 3 ≤ n) (hr : n - 1 ≤ N)
    (w : Equiv.Perm (Fin n)) (F : Model Unit N)
    (c : Unit → Fin N → AddMonoid.End (Chow.Group F.X)) (hc : IsTautologicalAction F c) :
    letI := F.smooth
    let A := extractionData w
    ∃ (Y : Scheme) (_ : IsNoetherian Y) (_ : IsIntegral Y) (p : Y ⟶ F.X) (_ : IsProper p)
      (W : BundleFlag ((pullback p).obj (shiftBundle (freeN F.X (n - 1)) (moveNumber w)))
        (moveNumber w))
      (φ : MovePolynomial (moveNumber w) →+* AddMonoid.End (Chow.Group Y))
      (pull : Chow.Group F.X →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group F.X),
      IsIncidenceFlagScheme A (Birational.canonical_valid hn w)
        (fixedColumnFlag F.X (n - 1)) p W ∧
      IsProjectiveTower p (List.ofFn fun j => A.b j - A.d j) ∧
      IsIntegralPreimagePullback p pull ∧ IsProperPushforwardOperator F.s p push ∧
      (∀ γ : Fin n →₀ ℕ, push (φ (siteTowerPolynomial A γ) (pull (fundamental F.X))) =
        evalOnFundamental (c ()) (fun _ => 0)
          (specializeUZero (residue A.b (D A.b * siteTowerPolynomial A γ)))) ∧
      (ChernDegeneracyInput.{0} →
        ∀ (v : Fin n → ℕ) (Z : Fin n → Y.Modules),
          (∀ i, Z i ≅ SheafOfModules.free (Fin (v i))) →
        ∀ a : ∀ i, W.obj (siteIndex A i) ⟶ Z i,
          (∀ i, Mono (a i)) → (∀ i, IsVectorBundle (cokernel (a i))) →
        ∀ γ : Fin n →₀ ℕ, IsEffective (push (φ (siteTowerPolynomial A γ)
          (pull (fundamental F.X))))) := by
  classical
  dsimp only
  let A := extractionData w
  have hA := Birational.canonical_valid hn w
  let E := fixedColumnFlag F.X (n - 1)
  have := F.smooth
  have := flagModel_isProper F
  obtain ⟨Y, hY, p, hp, W, L, K, z, u, pull, push, hW, hT, hL, hK, hz, hu, hf, hs, hm⟩ :=
    lem_tower hn A hA F.s E (isIso_fixedColumnFlag_last _ _)
  obtain ⟨hIntegral, _⟩ := hf F.X (𝟙 F.X)
  have : IsIntegral Y := IsIntegral.of_isIso (Limits.pullback.fst p (𝟙 F.X))
  let x : Bool → Fin N → AddMonoid.End (Chow.Group F.X) := fun b => if b then 0 else c ()
  let v := flagWeightEval x (oneFlag_roots_commute F hc)
  obtain ⟨M, hM, hcM⟩ := hc
  let U := initialSubflag (F.flag ()) hr
  let U' := U.baseChange p (Iso.refl _)
  let M₀ (i : Fin (n - 1)) := M () (i.castLE hr)
  let M' (i : Fin (n - 1)) := (pullback p).obj (M₀ i)
  have hM' : IsLineQuotientFamily U' M' :=
    flagLines_baseChange p U M₀ (initialSubflag_lines _ _ (hM ()))
  let t := p ≫ F.s
  let hM'r i := (bundleFlag_line_step U' hM' i).1
  let hLr j := (bundleFlag_line_step W hL j).1
  let φ := incidenceRootEval t M' L hM'r hLr
  have hrow (i : Fin (n - 1)) :
      letI := invertible_of_hasRank (hM'r i)
      φ (C (xVar (i.val + 1))) = -firstChernTotal (fieldChowSituation ℂ) t (M' i) := by
    simp only [φ, incidenceRootEval, rowMoveCoordinates, RingHom.comp_apply, eval₂Hom_C, xVar,
      eval₂Hom_X', Sum.elim_inl, Nat.add_sub_cancel, i.isLt, Nat.zero_lt_succ, and_self,
      dite_true]
    exact dualRootEval_X t _ _ (Sum.inl i)
  have hcol (j : Fin (moveNumber w)) :
      letI := invertible_of_hasRank (hLr j)
      φ (X j) = -firstChernTotal (fieldChowSituation ℂ) t (L j) := by
    simp only [φ, incidenceRootEval, rowMoveCoordinates, RingHom.comp_apply, eval₂Hom_X']
    exact dualRootEval_X t _ _ (Sum.inr j)
  have hrowPush (i : Fin (n - 1)) (ξ : Chow.Group Y) :
      push (φ (C (xVar (i.val + 1))) ξ) = v (xVar (i.val + 1)) (push ξ) := by
    let := invertible_of_hasRank (hM'r i)
    let := invertible_of_hasRank (hcM () (i.castLE hr)).1
    have h := eq_firstChernTotal ℂ F.s _ (hcM () (i.castLE hr))
    have hi : v (xVar (i.val + 1)) = -firstChernTotal (fieldChowSituation ℂ) F.s (M₀ i) :=
      (flagWeightEval_xVar x _ (i.castLE hr)).trans (neg_eq_iff_eq_neg.mp h)
    rw [hi, hs.unique (isProperPushforwardOperator_properPushTotal p ℂ F.s), hrow]
    exact lineRoot_properPushTotal ℂ F.s p (M₀ i) (hcM () (i.castLE hr)).1 ξ
  have hmove (j : Fin (moveNumber w)) : φ (X j) = -z j := by
    let := invertible_of_hasRank (hLr j)
    rw [hcol, eq_firstChernTotal ℂ t _ (hz j)]
  have hzero (i : Fin (n - 1)) : -u i = 0 := by
    rw [fixedColumn_operator_zero F.s hK hu i, neg_zero]
  refine ⟨Y, hY, inferInstance, p, hp, W, φ, pull, push, hW, hT, hf, hs, ?_, ?_⟩
  · intro γ
    have h := push_siteTowerPolynomial_of_tower A hA γ φ v pull push hrowPush
      (by simpa only [hmove, hzero] using hm) (fundamental F.X)
    exact h.trans (evalOnFundamental_eq_flagWeightEval x
      (oneFlag_roots_commute F ⟨M, hM, hcM⟩) _).symm
  · intro hd v₀ Z eZ a ha hQa γ
    let k : Fin (N + 1) := ⟨n - 1, Nat.lt_succ_of_le hr⟩
    let hU : IsVectorBundle ((pullback p).obj ((F.flag ()).obj k)) :=
      vectorBundle_pullback p ((F.flag ()).rank k).isVectorBundle
    let eRow := pullbackFreeIso F.s (Iso.refl (trivial N))
    have := F.represents.1 ()
    have hRowAmbient := (hasRank_of_iso (asIso ((F.flag ()).incl (Fin.last N)))
      ((F.flag ()).rank (Fin.last N))).isVectorBundle
    have := (F.flag ()).mono k
    have hE : HasRank (freeN F.X (n - 1)) (n - 1) := E.rank (Fin.last (n - 1))
    have hqE : IsVectorBundle (cokernel (𝟙 (freeN F.X (n - 1)))) :=
      (hasRank_zero_of_isZero (isZero_cokernel_of_epi _)).isVectorBundle
    have hgen : IsGloballyGenerated (dualSheaf
        (incidenceSum U' W hU (incidenceRankIndex A) (Fin.last (moveNumber w)) : Y.Modules)) :=
      globallyGenerated_relativeIncidenceSum_dual A hA p U W ((F.flag ()).rank k).isVectorBundle
        hE.isVectorBundle ((F.flag ()).incl k) (𝟙 (freeN F.X (n - 1)))
        ((F.flag ()).quotientBundle k) hqE eRow (Iso.refl _) (Fin.last (moveNumber w))
    have hUgen (i : Fin n) : IsGloballyGenerated (dualSheaf
        (U'.obj ⟨A.p i, Nat.lt_succ_of_le (site_p_le_rows A i)⟩)) := by
      let j : Fin (N + 1) := ⟨A.p i, Nat.lt_succ_of_le ((site_p_le_rows A i).trans hr)⟩
      obtain ⟨hmono, hquot⟩ := mono_and_vectorBundle_pullback p ((F.flag ()).incl j)
        ((F.flag ()).mono j) ((F.flag ()).quotientBundle j)
      exact @globallyGenerated_dual_of_trivial_ambient Y _ _
        ((pullback p).map ((F.flag ()).incl j)) hmono
        (((F.flag ()).rank j).pullback p).isVectorBundle (vectorBundle_pullback p hRowAmbient)
        hquot _ _ (pullbackFreeIso p eRow)
    -- The quotient `Z_c / W_(q_c)` has the complementary rank and is generated by the
    -- coordinate sections of the trivial bundle `Z_c`.
    let Q (i : Fin n) := cokernel (a i)
    let r (i : Fin n) := v₀ i - (siteIndex A i).val
    have hZ (i : Fin n) : HasRank (Z i) (v₀ i) :=
      hasRank_of_iso (eZ i).symm ⟨(SheafOfModules.free.generatingSections _).localGeneratorsData,
        inferInstance, fun _ => ⟨Equiv.refl _⟩⟩
    have hQ (i : Fin n) : HasRank (Q i) (r i) := by
      have := ha i
      exact hasRank_cokernel_sub (a i) _ _ (W.rank _) (hZ i) (hQa i)
    have hex (i : Fin n) :
        (ShortComplex.mk (a i) (cokernel.π (a i)) (cokernel.condition (a i))).ShortExact := by
      have := ha i
      exact ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel (a i))
    have hgQ (i : Fin n) : IsGloballyGenerated (Q i) :=
      ⟨@SheafOfModules.GeneratingSections.ofEpi _ _ _ _ _ _ _ _
        ((SheafOfModules.GeneratingSections.equivOfIso (eZ i).symm)
          (SheafOfModules.free.generatingSections (Fin (v₀ i)))) (cokernel.π (a i))
        (hex i).epi_g⟩
    exact siteInsertion_effective hd A hA (site_p_le_rows A) F.s p hf hs U' W hU M' hM' L hL
      φ hrow hcol Z Q v₀ r hZ hQ eZ a (fun i => cokernel.π (a i))
      (fun i => cokernel.condition (a i)) hex hgen hUgen hgQ γ

/-- The effectiveness step in the proof of Theorem 2.5 (Section 4.5). Since `u = 0`, the
ambient `V` of the universal flag `W`, a direct sum of copies of the fixed space `E`, is a
trivial bundle, so `∏_c 1/c(W_(q_c); t_c) = ∏_c c(V/W_(q_c); t_c)`. Each `V/W_(q_c)` is a
quotient of the trivial bundle `V`, so Lemma 4.3 and properness of `π` show that the
specialized residue is an effective class on `F_N`. It is the pushforward of the
coefficient of `t^γ` in `c_top(A^*) ∏_c c(U_(p_c)^*; t_c) c(V/W_(q_c); t_c)`. -/
theorem oneFlag_ambientResidue_effective (hd : ChernDegeneracyInput.{0}) {n N : ℕ}
    (hn : 3 ≤ n) (hr : n - 1 ≤ N) (w : Equiv.Perm (Fin n)) (F : Model Unit N)
    (c : Unit → Fin N → AddMonoid.End (Chow.Group F.X)) (hc : IsTautologicalAction F c)
    (γ : Fin n →₀ ℕ) :
    let A := extractionData w
    IsEffective (evalOnFundamental (c ()) (fun _ => 0)
      (specializeUZero (residue A.b (D A.b * siteTowerPolynomial A γ)))) := by
  obtain ⟨Y, _, _, p, _, W, φ, pull, push, _, _, _, _, hpush, hEff⟩ :=
    oneFlag_siteTower_push hn hr w F c hc
  -- The trivial ambient `V` of `W`, with one coordinate for each power of `z` and each
  -- coordinate of `E`.
  let V := (pullback p).obj (shiftBundle (freeN F.X (n - 1)) (moveNumber w))
  let eV : V ≅ SheafOfModules.free (Fin ((moveNumber w + 1) * (n - 1))) :=
    pullbackFreeIso p (shiftBundleFreeIso (Iso.refl _) (moveNumber w)) ≪≫
      (SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).mapIso
        (Fintype.equivFinOfCardEq (by simp)).toIso
  simpa only [hpush γ] using hEff hd (fun _ => (moveNumber w + 1) * (n - 1)) (fun _ => V)
    (fun _ => eV) (fun i => W.incl (siteIndex _ i)) (fun i => W.mono _)
    (fun i => W.quotientBundle _) γ

/-- The specialized residue acts effectively on the fundamental class of the actual
one-flag model, conditional only on factoring the universal site inclusions through the
site spaces `V_c` of Lemma 6.1 of the longer version of the paper. This was the route of
the longer version; Theorem 2.5 now uses `oneFlag_ambientResidue_effective` instead. -/
theorem oneFlag_siteResidue_effective (hd : ChernDegeneracyInput.{0}) {n N : ℕ}
    (hn : 3 ≤ n) (hr : n - 1 ≤ N) (w : Equiv.Perm (Fin n))
    (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (F : Model Unit N) (c : Unit → Fin N → AddMonoid.End (Chow.Group F.X))
    (hc : IsTautologicalAction F c)
    (hsite : ∀ {Y : Scheme} [IsNoetherian Y] [IsIntegral Y] (p : Y ⟶ F.X) [IsProper p]
      (W : BundleFlag ((pullback p).obj (shiftBundle (freeN F.X (n - 1)) (moveNumber w)))
        (moveNumber w)),
      IsIncidenceFlagScheme (extractionData w) (Birational.canonical_valid hn w)
        (fixedColumnFlag F.X (n - 1)) p W →
      ∀ i : Fin n, ∃ a : W.obj (siteIndex (extractionData w) i) ⟶
        (pullback p).obj (constantSiteBundle F.X w i),
        a ≫ pulledSiteInclusion (w := w) (c := i) p = W.incl (siteIndex (extractionData w) i))
    (γ : Fin n →₀ ℕ) :
    let A := extractionData w
    IsEffective (evalOnFundamental (c ()) (fun _ => 0)
      (specializeUZero (residue A.b (D A.b * siteTowerPolynomial A γ)))) := by
  obtain ⟨Y, hY, hInt, p, hp, W, φ, pull, push, hW, _, _, _, hpush, hEff⟩ :=
    oneFlag_siteTower_push hn hr w F c hc
  choose a ha using hsite p W hW
  have hQ (i : Fin n) := pulledSiteQuotient_of_factorization p w i W (a i) (ha i) hn hw
  let eSite (i : Fin n) : (pullback p).obj (constantSiteBundle F.X w i) ≅
      freeN Y (moveNumber w + (n - (i.val + 1))) :=
    pullbackFreeIso p (Iso.refl _) ≪≫
      (SheafOfModules.freeFunctor (R := Y.ringCatSheaf)).mapIso
        (Fintype.equivFinOfCardEq (card_siteVectorCoordinate hn w hw i)).toIso
  simpa only [hpush γ] using hEff hd (fun i => moveNumber w + (n - (i.val + 1)))
    (fun i => (pullback p).obj (constantSiteBundle F.X w i)) eSite a (fun i => (hQ i).1)
    (fun i => (hQ i).2.1.isVectorBundle) γ

end TasepSchubert.Geometry
