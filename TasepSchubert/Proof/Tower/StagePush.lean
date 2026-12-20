/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Tower.ConstructionFlags
public import TasepSchubert.Proof.Tower.GeometricMoment
public import TasepSchubert.Proof.Tower.PolynomialPush
import TasepSchubert.Bridge.ProjectiveLinesCompare
import TasepSchubert.Bridge.ProjectivePullback
import TasepSchubert.Proof.Chow.TowerOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.CokernelComp
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.TowerRestriction

/-!
# Polynomial pushforward on the incidence stages

Evaluate the two sets of flag roots in the commuting Chow operators, apply the geometric
moment to the last flag line, and iterate in reverse order.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Tower

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Chow Bridge MvPolynomial
open Stacks.Algebraization (pullbackObjFactorIso)
open Scheme.Modules (pullbackComp pullbackId)
open Stacks.Chow (fieldChowSituation)

/-- Evaluate the earlier flag variables and the base variables in one commutative subring. -/
def stagePolynomialEval {ι κ B : Type*} [Ring B] (z : ι → B) (u : κ → B)
    (hc : ∀ i j, Commute (Sum.elim z u i) (Sum.elim z u j)) :
    MvPolynomial ι (MvPolynomial κ ℤ) →+* B :=
  (evalCommutingOperators (Sum.elim z u) hc).comp (sumRingEquiv ℤ ι κ).symm.toRingHom

/-- The evaluated flag variable is its root. -/
@[simp] theorem stagePolynomialEval_X {ι κ B : Type*} [Ring B] (z : ι → B) (u : κ → B)
    (hc : ∀ i j, Commute (Sum.elim z u i) (Sum.elim z u j)) (i : ι) :
    stagePolynomialEval z u hc (X i) = z i := by
  simp [stagePolynomialEval, sumRingEquiv_symm_X]

/-- Base coefficients evaluate in the base roots alone. -/
@[simp] theorem stagePolynomialEval_C {ι κ B : Type*} [Ring B] (z : ι → B) (u : κ → B)
    (hc : ∀ i j, Commute (Sum.elim z u i) (Sum.elim z u j)) (q : MvPolynomial κ ℤ) :
    stagePolynomialEval z u hc (C q) =
      evalCommutingOperators u (fun i j => hc (Sum.inr i) (Sum.inr j)) q := by
  have h : (stagePolynomialEval z u hc).comp C =
      evalCommutingOperators u (fun i j => hc (Sum.inr i) (Sum.inr j)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change stagePolynomialEval z u hc (a : MvPolynomial ι (MvPolynomial κ ℤ)) =
        evalCommutingOperators u (fun i j => hc (Sum.inr i) (Sum.inr j))
          (a : MvPolynomial κ ℤ)
      rw [map_intCast, map_intCast]
    · intro i
      rw [RingHom.comp_apply]
      change evalCommutingOperators (Sum.elim z u) hc ((sumRingEquiv ℤ ι κ).symm (C (X i))) = _
      rw [sumRingEquiv_symm_C_X, evalCommutingOperators_X]
      exact (evalCommutingOperators_X u (fun j k => hc (Sum.inr j) (Sum.inr k)) i).symm
  exact DFunLike.congr_fun h q

/-- Evaluation of a flag monomial gives exactly the ordered product of operators. -/
@[simp] theorem stagePolynomialEval_monomial_one {m : ℕ} {κ B : Type*} [Ring B]
    (z : Fin m → B) (u : κ → B)
    (hc : ∀ i j, Commute (Sum.elim z u i) (Sum.elim z u j)) (a : Fin m →₀ ℕ) :
    stagePolynomialEval z u hc (monomial a 1) = orderedPowers z a := by
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← List.prod_ofFn,
    map_list_prod, List.map_ofFn, orderedPowers]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  change stagePolynomialEval z u hc (X i ^ a i) = z i ^ a i
  rw [map_pow, stagePolynomialEval_X]

private theorem end_add_apply {H : Type*} [AddCommGroup H] (a b : AddMonoid.End H) (x : H) :
    (a + b) x = a x + b x := rfl

private theorem end_mul_apply {H : Type*} [AddCommGroup H] (a b : AddMonoid.End H) (x : H) :
    (a * b) x = a (b x) := rfl

/-- A linear map intertwining the two sets of roots satisfies the projection formula for every
prefix polynomial, regardless of the additive Chow coefficient it acts on. -/
theorem stagePolynomialEval_intertwine {ι ι' κ H H' : Type*}
    [AddCommGroup H] [AddCommGroup H'] (f : ι → ι') (p : H' →+ H)
    (z : ι → AddMonoid.End H) (u : κ → AddMonoid.End H)
    (z' : ι' → AddMonoid.End H') (u' : κ → AddMonoid.End H')
    (hc : ∀ i j, Commute (Sum.elim z u i) (Sum.elim z u j))
    (hc' : ∀ i j, Commute (Sum.elim z' u' i) (Sum.elim z' u' j))
    (hz : ∀ i x, p (z' (f i) x) = z i (p x)) (hu : ∀ i x, p (u' i x) = u i (p x))
    (q : MvPolynomial ι (MvPolynomial κ ℤ)) (x : H') :
    p (stagePolynomialEval z' u' hc' (rename f q) x) = stagePolynomialEval z u hc q (p x) := by
  induction q using MvPolynomial.induction_on generalizing x with
  | C q =>
    simp only [rename_C, stagePolynomialEval_C]
    induction q using MvPolynomial.induction_on generalizing x with
    | C a =>
      change p (evalCommutingOperators u' _ (a : MvPolynomial κ ℤ) x) =
        evalCommutingOperators u _ (a : MvPolynomial κ ℤ) (p x)
      rw [map_intCast, map_intCast, AddMonoid.End.intCast_apply, AddMonoid.End.intCast_apply,
        map_zsmul]
    | add q r hq hr =>
      simp only [map_add, end_add_apply, hq, hr]
    | mul_X q i hq =>
      rw [map_mul, end_mul_apply, hq, map_mul, end_mul_apply,
        evalCommutingOperators_X u' (fun i j => hc' (Sum.inr i) (Sum.inr j)) i,
        evalCommutingOperators_X u (fun i j => hc (Sum.inr i) (Sum.inr j)) i, hu]
  | add q r hq hr => simp only [map_add, end_add_apply, hq, hr]
  | mul_X q i hq =>
    rw [map_mul, map_mul, end_mul_apply, hq, map_mul, end_mul_apply, rename_X,
      stagePolynomialEval_X, stagePolynomialEval_X, hz]

section FlagTransport

local notation "pb" => Scheme.Modules.pullback

/-- The classifying comparison of subbundles induces the comparison of their quotient lines. -/
theorem IsBundleFlagLift.lineQuotientIso {S X Y : Scheme} {V : S.Modules} {r : ℕ}
    {v : X ⟶ S} {w : Y ⟶ S} {g : Y ⟶ X} [Flat g]
    {W : BundleFlag ((pb v).obj V) r} {U : BundleFlag ((pb w).obj V) r}
    (h : IsBundleFlagLift W U g) {L : Fin r → X.Modules} {M : Fin r → Y.Modules}
    (hL : IsLineQuotientFamily W L) (hM : IsLineQuotientFamily U M) (i : Fin r) :
    Nonempty (M i ≅ (pb g).obj (L i)) := by
  obtain ⟨a, ha, ⟨e⟩⟩ := hL i
  obtain ⟨b, hb, ⟨f⟩⟩ := hM i
  obtain ⟨hg, h⟩ := h
  obtain ⟨α, hα⟩ := h i.castSucc
  obtain ⟨β, hβ⟩ := h i.succ
  have := (mono_and_vectorBundle_pullback g _ (W.mono i.succ) (W.quotientBundle i.succ)).1
  have hm : Mono ((pb g).map (W.incl i.succ) ≫ (pullbackObjFactorIso V g hg).hom) := mono_comp _ _
  have he : b ≫ β.hom = α.hom ≫ (pb g).map a := by
    apply (cancel_mono ((pb g).map (W.incl i.succ) ≫ (pullbackObjFactorIso V g hg).hom)).mp
    rw [Category.assoc, hβ, hb, Category.assoc, ← Functor.map_comp_assoc, ha, hα]
  have := W.mono i.castSucc
  have : Mono a := mono_of_mono_fac ha
  let T := ShortComplex.mk a (cokernel.π a) (cokernel.condition a)
  have hT : T.ShortExact := ShortComplex.ShortExact.mk (ShortComplex.exact_cokernel a)
  have hT' := Stacks.Chow.GenuineChern.shortExact_map_pullback g T hT
  exact ⟨f.symm ≪≫ cokernel.mapIso b ((pb g).map a) α β he ≪≫
    Stacks.Chow.GenuineChern.cokernelIsoOfShortExact hT' ≪≫ (pb g).mapIso e⟩

/-- Apply the proper projection formula to a root whose upper line is identified by pullback. -/
theorem lineRoot_properPushTotal_of_iso {X Y : Scheme} [IsNoetherian X] [IsNoetherian Y]
    (s : X ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType s]
    (p : Y ⟶ X) [IsProper p] {t : Y ⟶ (fieldChowSituation ℂ).S} [LocallyOfFiniteType t]
    (ht : p ≫ s = t) {L : X.Modules} {M : Y.Modules} (hL : HasRank L 1) (hM : HasRank M 1)
    (e : M ≅ (pb p).obj L) (x : Chow.Group Y) :
    letI := invertible_of_hasRank hL
    letI := invertible_of_hasRank hM
    let C₀ := fieldChowSituation ℂ
    properPushTotal C₀ s p ((-firstChernTotal C₀ t M) x) =
      (-firstChernTotal C₀ s L) (properPushTotal C₀ s p x) := by
  subst t
  let := invertible_of_hasRank hL
  let := invertible_of_hasRank hM
  let := Stacks.Chow.GenuineChern.isInvertible_pullback p L
  dsimp only
  rw [firstChernTotal_line_iso ℂ (p ≫ s) e, lineRoot_properPushTotal ℂ s p L hL]

end FlagTransport

section StageData

attribute [local instance] Abelian.hasFiniteBiproducts

local notation "pb" => Scheme.Modules.pullback

/-- Geometric data for the projective steps over their initial base. The chosen last quotient
line at each stage is the tautological line itself. The prefix comparison is a comparison of
flags in the ambient sheaf, not a separate compatibility hypothesis on Chow operators. -/
structure StagePushData {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid)
    (Y : Fin (m + 1) → Scheme) {E : (Y 0).Modules} (F : BundleFlag E (n - 1)) where
  /-- The composite projection from each stage to the base. -/
  toBase : ∀ k, Y k ⟶ Y 0
  /-- The initial projection is the identity. -/
  toBase_zero : toBase 0 = 𝟙 _
  /-- The projective projection from each noninitial stage to its predecessor. -/
  step : ∀ j : Fin m, Y j.succ ⟶ Y j.castSucc
  /-- The projective projections make up the composite. -/
  comp_toBase : ∀ j, step j ≫ toBase j.castSucc = toBase j.succ
  /-- The universal partial flag on each stage. -/
  flag : ∀ k, BundleFlag ((pb (toBase k)).obj (shiftBundle E m)) k.val
  /-- The successive quotient lines of the universal partial flag. -/
  line : ∀ k, Fin k.val → (Y k).Modules
  /-- Each chosen line is the corresponding quotient in the flag. -/
  line_quotient : ∀ k, IsLineQuotientFamily (flag k) (line k)
  /-- Pulling back a prefix along the step gives the corresponding truncation of the new flag. -/
  prefix_lift : ∀ j,
    IsBundleFlagLift (flag j.castSucc) (truncateBundleFlag (flag j.succ)) (step j)
  /-- Inclusion of the old flag in the next degree-zero-plus-shift bound. -/
  oldIncl : ∀ j : Fin m, (flag j.castSucc).obj (Fin.last j.val) ⟶
    (pb (toBase j.castSucc)).obj
        (F.obj ⟨A.b j + 1, Nat.succ_lt_succ (hA.2 j)⟩) ⊞
      (flag j.castSucc).obj ⟨A.lambda j, Nat.lt_succ_of_le (Nat.sub_le j.val (A.d j))⟩
  /-- The old flag is included in the bound as a subbundle. -/
  oldIncl_mono : ∀ j, Mono (oldIncl j)
  /-- The quotient rank is one above the fiber dimension. -/
  quotient_rank : ∀ j, HasRank (cokernel (oldIncl j)) (A.b j - A.d j + 1)
  /-- The last line quotient is included as the universal line in the new chosen quotient. -/
  tautological : ∀ j, line j.succ (Fin.last j.val) ⟶ (pb (step j)).obj (cokernel (oldIncl j))
  /-- Each projection represents the indicated line choices. -/
  projective : ∀ j, IsProjectiveBundleOfLines (step j) (cokernel (oldIncl j)) (tautological j)

namespace StagePushData

variable {n m : ℕ} {A : ExtractionData n m} {hA : A.Valid} {Y : Fin (m + 1) → Scheme}
  {E : (Y 0).Modules} {F : BundleFlag E (n - 1)} (D : StagePushData A hA Y F)

/-- Earlier flag roots are compared by the actual classifying maps. -/
theorem line_old_iso (j : Fin m) (i : Fin j.val) :
    Nonempty (D.line j.succ i.castSucc ≅ (pb (D.step j)).obj (D.line j.castSucc i)) := by
  have := (projectiveTower_of_lines (D.projective j) _ (D.quotient_rank j)).choose_spec.1
  have hq : IsLineQuotientFamily (truncateBundleFlag (D.flag j.succ))
      (fun i : Fin j.val => D.line j.succ i.castSucc) := fun i => D.line_quotient j.succ i.castSucc
  exact (D.prefix_lift j).lineQuotientIso (D.line_quotient j.castSucc) hq i

/-- Line choices in a positive rank quotient are proper. -/
theorem proper_step (j : Fin m) : IsProper (D.step j) :=
  (projectiveTower_of_lines (D.projective j) _ (D.quotient_rank j)).choose

/-- Line choices in a positive rank quotient are smooth. -/
theorem smooth_step (j : Fin m) : Smooth (D.step j) :=
  (projectiveTower_of_lines (D.projective j) _ (D.quotient_rank j)).choose_spec.1

/-- The successive fiber dimensions are the stated `b_j - d_j`. -/
theorem relative_step (j : Fin m) :
    letI := D.proper_step j
    RelativeDimension (D.step j) (A.b j - A.d j) :=
  (projectiveTower_of_lines (D.projective j) _ (D.quotient_rank j)).choose_spec.2.1

/-- Composition of the projective steps is proper. -/
theorem proper_toBase (k : Fin (m + 1)) : IsProper (D.toBase k) := by
  induction k using Fin.induction with
  | zero => rw [D.toBase_zero]; infer_instance
  | succ j hk =>
    have := D.proper_step j
    rw [← D.comp_toBase j]
    infer_instance

/-- Composition of the smooth projective steps is flat. -/
theorem flat_toBase (k : Fin (m + 1)) : Flat (D.toBase k) := by
  induction k using Fin.induction with
  | zero => rw [D.toBase_zero]; infer_instance
  | succ j hk =>
    have := D.smooth_step j
    rw [← D.comp_toBase j]
    infer_instance

variable [∀ k, IsNoetherian (Y k)]
  (s : Y 0 ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType s]

/-- Total proper pushforward along one of the actual stage maps. -/
def push (j : Fin m) : Chow.Group (Y j.succ) →+ Chow.Group (Y j.castSucc) :=
  letI := D.proper_toBase j.castSucc
  letI := D.proper_step j
  properPushTotal (fieldChowSituation ℂ) (D.toBase j.castSucc ≫ s) (D.step j)

/-- Total flat pullback along one of the actual stage maps. -/
def pull (j : Fin m) : Chow.Group (Y j.castSucc) →+ Chow.Group (Y j.succ) :=
  letI := D.proper_toBase j.castSucc
  letI := D.proper_step j
  letI := D.smooth_step j
  pullTotal (fieldChowSituation ℂ) (D.toBase j.castSucc ≫ s) (D.step j) _ (D.relative_step j)

/-- Total proper pushforward along the projection all the way to the base. -/
def down (k : Fin (m + 1)) : Chow.Group (Y k) →+ Chow.Group (Y 0) :=
  letI := D.proper_toBase k
  properPushTotal (fieldChowSituation ℂ) s (D.toBase k)

/-- The geometric single-stage pullback sends an integral cycle to its integral inverse image. -/
theorem pull_spec (j : Fin m) : IsIntegralPreimagePullback (D.step j) (D.pull s j) := by
  let := D.proper_toBase j.castSucc
  let := D.proper_step j
  let := D.smooth_step j
  obtain ⟨_, _, _, ht⟩ := projectiveTower_of_lines (D.projective j) _ (D.quotient_rank j)
  exact isIntegralPreimagePullback_pullTotal (fieldChowSituation ℂ)
    (D.toBase j.castSucc ≫ s) (D.step j) _ (D.relative_step j) ht

include s in
/-- Composite pullback is characterized on integral generators. -/
theorem exists_up (k : Fin (m + 1)) : ∃ f, IsIntegralPreimagePullback (D.toBase k) f := by
  induction k using Fin.induction with
  | zero => rw [D.toBase_zero]; exact ⟨_, isIntegralPreimagePullback_id _⟩
  | succ j hk =>
    obtain ⟨f, hf⟩ := hk
    rw [← D.comp_toBase j]
    exact ⟨_, (D.pull_spec s j).comp hf⟩

/-- The integral-preimage pullback to the indicated stage. -/
def up (k : Fin (m + 1)) : Chow.Group (Y 0) →+ Chow.Group (Y k) := (D.exists_up s k).choose

/-- The chosen pullback is the inverse-image map for the whole projection. -/
theorem up_spec (k : Fin (m + 1)) : IsIntegralPreimagePullback (D.toBase k) (D.up s k) :=
  (D.exists_up s k).choose_spec

/-- The stage's complete base filtration is the inverse image of the original flag. -/
def baseFiltration (M : Fin (n - 1) → (Y 0).Modules) (hM : IsLineQuotientFamily F M)
    (k : Fin (m + 1)) : MomentFiltration (Y k) (n - 1) :=
  letI := D.flat_toBase k
  (MomentFiltration.ofBundleFlag F M hM).pullback (D.toBase k)

/-- The universal partial flag, presented by its successive exact sequences. -/
def flagFiltration (k : Fin (m + 1)) : MomentFiltration (Y k) k.val :=
  MomentFiltration.ofBundleFlag (D.flag k) (D.line k) (D.line_quotient k)

/-- The divisor operator of a specified line of rank one. -/
def stageLineChern {X : Scheme} [IsNoetherian X] (t : X ⟶ (fieldChowSituation ℂ).S)
    [LocallyOfFiniteType t] (L : X.Modules) (hL : HasRank L 1) : AddMonoid.End (Chow.Group X) :=
  letI := invertible_of_hasRank hL
  firstChernTotal (fieldChowSituation ℂ) t L

private theorem neg_stageLineChern_commute {X : Scheme} [IsNoetherian X]
    (t : X ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType t]
    {L M : X.Modules} (hL : HasRank L 1) (hM : HasRank M 1) :
    Commute (-stageLineChern t L hL) (-stageLineChern t M hM) := by
  let := invertible_of_hasRank hL
  let := invertible_of_hasRank hM
  let := (hasRank_iff L 1).mp hL
  let := (hasRank_iff M 1).mp hM
  exact lineRoots_commute ℂ t L M

/-- First Chern operators of the successive flag lines on a stage. -/
def flagChern (k : Fin (m + 1)) (i : Fin k.val) : AddMonoid.End (Chow.Group (Y k)) :=
  letI := D.proper_toBase k
  stageLineChern (D.toBase k ≫ s) (D.line k i) ((D.flagFiltration k).lineRank i)

/-- First Chern operators of the inverse images of the base lines. -/
def baseChern (M : Fin (n - 1) → (Y 0).Modules) (hM : IsLineQuotientFamily F M)
    (k : Fin (m + 1)) (i : Fin (n - 1)) : AddMonoid.End (Chow.Group (Y k)) :=
  letI := D.proper_toBase k
  stageLineChern (D.toBase k ≫ s) ((D.baseFiltration M hM k).line i)
    ((D.baseFiltration M hM k).lineRank i)

/-- All flag and base roots on a stage lie in a common commutative operator subring. -/
theorem roots_commute (M : Fin (n - 1) → (Y 0).Modules)
    (hM : IsLineQuotientFamily F M) (k : Fin (m + 1))
    (i j : Fin k.val ⊕ Fin (n - 1)) :
    Commute (Sum.elim (fun i => -D.flagChern s k i) (fun i => -D.baseChern s M hM k i) i)
      (Sum.elim (fun i => -D.flagChern s k i) (fun i => -D.baseChern s M hM k i) j) := by
  let := D.proper_toBase k
  cases i <;> cases j <;> exact neg_stageLineChern_commute (D.toBase k ≫ s) _ _

/-- Evaluation at the dual roots on the indicated partial flag. -/
def eval (M : Fin (n - 1) → (Y 0).Modules) (hM : IsLineQuotientFamily F M) (k : Fin (m + 1)) :
    MvPolynomial (Fin k.val) (MvPolynomial (Fin (n - 1)) ℤ) →+*
      AddMonoid.End (Chow.Group (Y k)) :=
  stagePolynomialEval (fun i => -D.flagChern s k i) (fun i => -D.baseChern s M hM k i)
    (D.roots_commute s M hM k)

omit [∀ k, IsNoetherian (Y k)] [LocallyOfFiniteType s] in
private theorem step_over_s (j : Fin m) :
    D.step j ≫ (D.toBase j.castSucc ≫ s) = D.toBase j.succ ≫ s := by
  rw [← Category.assoc, D.comp_toBase j]

/-- Pullback comparison of the old flag and pullback composition for the base flag yield the
projection formula for each polynomial in the roots already built. -/
theorem eval_step_projection (M : Fin (n - 1) → (Y 0).Modules) (hM : IsLineQuotientFamily F M)
    (j : Fin m) (q : MvPolynomial (Fin j.val) (MvPolynomial (Fin (n - 1)) ℤ))
    (x : Chow.Group (Y j.succ)) :
    D.push s j (D.eval s M hM j.succ (rename Fin.castSucc q) x) =
      D.eval s M hM j.castSucc q (D.push s j x) := by
  unfold eval
  apply stagePolynomialEval_intertwine
  · intro i y
    let := D.proper_step j
    let := D.proper_toBase j.castSucc
    let := D.proper_toBase j.succ
    obtain ⟨e⟩ := D.line_old_iso j i
    exact lineRoot_properPushTotal_of_iso (D.toBase j.castSucc ≫ s) (D.step j)
      (D.step_over_s s j) ((D.flagFiltration j.castSucc).lineRank i)
      ((D.flagFiltration j.succ).lineRank i.castSucc) e y
  · intro i y
    let := D.proper_step j
    let := D.proper_toBase j.castSucc
    let := D.proper_toBase j.succ
    let e := (pullbackObjFactorIso (M i) (D.step j) (D.comp_toBase j)).symm
    exact lineRoot_properPushTotal_of_iso (D.toBase j.castSucc ≫ s) (D.step j)
      (D.step_over_s s j) ((D.baseFiltration M hM j.castSucc).lineRank i)
      ((D.baseFiltration M hM j.succ).lineRank i) e y

/-- Evaluate a polynomial in base roots in the ordered operator convention. -/
theorem eval_base (M : Fin (n - 1) → (Y 0).Modules) (hM : IsLineQuotientFamily F M)
    (k : Fin (m + 1)) (q : MvPolynomial (Fin (n - 1)) ℤ) :
    D.eval s M hM k (C q) = evalOperators (fun i => -D.baseChern s M hM k i) q := by
  rw [eval, stagePolynomialEval_C]
  exact evalCommutingOperators_eq_evalOperators _ (fun i j => D.roots_commute s M hM k
    (Sum.inr i) (Sum.inr j)) q

/-- The operator of a base variable is the negative first Chern operator of its pulled-back
line. -/
theorem eval_base_X (M : Fin (n - 1) → (Y 0).Modules) (hM : IsLineQuotientFamily F M)
    (k : Fin (m + 1)) (i : Fin (n - 1)) :
    D.eval s M hM k (C (X i)) = -D.baseChern s M hM k i := by
  rw [eval, stagePolynomialEval_C]
  exact evalCommutingOperators_X _ _ i

/-- The operator of a flag variable is the negative first Chern operator of its quotient line. -/
theorem eval_flag_X (M : Fin (n - 1) → (Y 0).Modules) (hM : IsLineQuotientFamily F M)
    (k : Fin (m + 1)) (i : Fin k.val) :
    D.eval s M hM k (X i) = -D.flagChern s k i := stagePolynomialEval_X _ _ _ i

private theorem stageLineChern_over_congr {X : Scheme} [IsNoetherian X]
    {s t : X ⟶ (fieldChowSituation ℂ).S} [LocallyOfFiniteType s] [LocallyOfFiniteType t]
    (h : s = t) (L : X.Modules) (hL : HasRank L 1) :
    stageLineChern s L hL = stageLineChern t L hL := by
  subst t
  rfl

/-- The moment of the new line is precisely the prefix residue, evaluated on the preceding
stage at its base and old-flag roots. -/
theorem eval_step_moment (M : Fin (n - 1) → (Y 0).Modules) (hM : IsLineQuotientFamily F M)
    (j : Fin m) (a : ℕ) (x : Chow.Group (Y j.castSucc)) :
    D.push s j ((D.eval s M hM j.succ (X (Fin.last j.val)) ^ a) (D.pull s j x)) =
      D.eval s M hM j.castSucc (residueUnivariate (A.b j)
        (fun k => C (X ⟨k.val, k.isLt.trans_le (Nat.succ_le_of_lt (hA.2 j))⟩))
        (Polynomial.X ^ a * ∏ i ∈ A.I j, (Polynomial.X - Polynomial.C
          (prefixVariable (MvPolynomial (Fin (n - 1)) ℤ) j i)))) x := by
  let := D.proper_toBase j.castSucc
  let := D.proper_toBase j.succ
  let := D.proper_step j
  let := D.smooth_step j
  let U := (D.baseFiltration M hM j.castSucc).take (A.b j + 1) (Nat.succ_le_of_lt (hA.2 j))
  let W := D.flagFiltration j.castSucc
  let R := MvPolynomial (Fin (n - 1)) ℤ
  let u (k : Fin (A.b j + 1)) : MvPolynomial (Fin j.val) R :=
    C (X (k.castLE (Nat.succ_le_of_lt (hA.2 j))))
  have h := @geometric_step_moment_biprod n m A hA j (Y j.castSucc) (Y j.succ)
    _ _ (D.toBase j.castSucc ≫ s) _ (D.step j) _ _ (D.relative_step j) U W (D.oldIncl j)
    (D.oldIncl_mono j) _ _ (D.projective j) (D.quotient_rank j)
    _ _ (D.eval s M hM j.castSucc) u (prefixVariable R j)
    (fun i => D.eval_base_X s M hM j.castSucc (i.castLE (Nat.succ_le_of_lt (hA.2 j))))
    (fun i => by rw [prefixVariable_castLE]; exact D.eval_flag_X s M hM j.castSucc i) a x
  let Mj := D.line j.succ (Fin.last j.val)
  have hr : HasRank Mj 1 := (D.flagFiltration j.succ).lineRank _
  change D.push s j (((-stageLineChern (D.step j ≫ (D.toBase j.castSucc ≫ s)) Mj hr) ^ a)
    (D.pull s j x)) = _ at h
  rw [stageLineChern_over_congr (D.step_over_s s j) Mj hr] at h
  rw [D.eval_flag_X]
  exact h

private theorem down_zero (x : Chow.Group (Y 0)) : D.down s 0 x = x := by
  let := D.proper_toBase 0
  have h := isProperPushforwardOperator_properPushTotal (D.toBase 0) ℂ s
  have hi (f : Y 0 ⟶ Y 0) [IsProper f] (hf : f = 𝟙 _) :
      IsProperPushforwardOperator s f (AddMonoidHom.id _) := by
    subst f
    exact isProperPushforwardOperator_id s
  exact DFunLike.congr_fun (h.unique (hi _ D.toBase_zero)) x

private theorem up_zero (x : Chow.Group (Y 0)) : D.up s 0 x = x := by
  have hi : IsIntegralPreimagePullback (D.toBase 0) (AddMonoidHom.id _) := by
    rw [D.toBase_zero]
    exact isIntegralPreimagePullback_id _
  exact DFunLike.congr_fun ((D.up_spec s 0).unique hi) x

private theorem push_eq_of_map_eq {X Z : Scheme} [IsNoetherian X] [IsNoetherian Z]
    (s₀ : Z ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType s₀]
    {p q : X ⟶ Z} [IsProper p] [IsProper q] (h : p = q) :
    properPushTotal (fieldChowSituation ℂ) s₀ p =
      properPushTotal (fieldChowSituation ℂ) s₀ q := by
  subst q
  rfl

private theorem down_succ (j : Fin m) (x : Chow.Group (Y j.succ)) :
    D.down s j.succ x = D.down s j.castSucc (D.push s j x) := by
  let := D.proper_toBase j.castSucc
  let := D.proper_toBase j.succ
  let := D.proper_step j
  rw [down, push, down, properPushTotal_comp,
    push_eq_of_map_eq s (D.comp_toBase j)]

private theorem up_succ (j : Fin m) (x : Chow.Group (Y 0)) :
    D.up s j.succ x = D.pull s j (D.up s j.castSucc x) := by
  have h := (D.pull_spec s j).comp (D.up_spec s j.castSucc)
  rw [D.comp_toBase j] at h
  exact DFunLike.congr_fun ((D.up_spec s j.succ).unique h) x

/-- The total push to the base is the proper pushforward of the composite projection. -/
theorem down_spec (k : Fin (m + 1)) :
    letI := D.proper_toBase k
    IsProperPushforwardOperator s (D.toBase k) (D.down s k) := by
  let := D.proper_toBase k
  exact isProperPushforwardOperator_properPushTotal _ ℂ s

private theorem stageLineChern_pullback_id {X : Scheme} [IsNoetherian X]
    (s₀ : X ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType s₀]
    {p : X ⟶ X} [LocallyOfFiniteType p] (hp : p = 𝟙 X) (L : X.Modules)
    (hL : HasRank L 1) (hpL : HasRank ((pb p).obj L) 1) :
    stageLineChern (p ≫ s₀) ((pb p).obj L) hpL = stageLineChern s₀ L hL := by
  subst p
  rw [stageLineChern_over_congr (Category.id_comp s₀) _ hpL]
  let := invertible_of_hasRank hL
  let := invertible_of_hasRank hpL
  exact firstChernTotal_line_iso ℂ s₀ ((pullbackId X).app L)

/-- The polynomial pushforward in the statement of Lemma 4.2, for actual projective stages.
The `up` and `down` maps are the inverse-image and proper pushforward of the total projection. -/
theorem polynomial_push (M : Fin (n - 1) → (Y 0).Modules) (hM : IsLineQuotientFamily F M)
    (c : Fin m → AddMonoid.End (Chow.Group (Y (Fin.last m))))
    (u : Fin (n - 1) → AddMonoid.End (Chow.Group (Y 0)))
    (hc : ∀ j, IsFirstChernOperator (D.line (Fin.last m) j) (c j))
    (hu : ∀ k, IsFirstChernOperator (M k) (u k))
    (g : (Fin m →₀ ℕ) →₀ Chow.Group (Y 0)) :
    D.down s (Fin.last m) (g.sum fun a ξ => (orderedPowers (fun j => -c j) a)
      (D.up s (Fin.last m) ξ)) =
      g.sum fun a ξ => evalOperators (fun k => -u k) (towerResidue A hA a) ξ := by
  have hc' (i : Fin m) : c i = D.flagChern s (Fin.last m) i := by
    let := D.proper_toBase (Fin.last m)
    let := invertible_of_hasRank (hc i).1
    exact eq_firstChernTotal ℂ (D.toBase (Fin.last m) ≫ s) _ (hc i)
  have hu' (i : Fin (n - 1)) : u i = D.baseChern s M hM 0 i := by
    let := D.proper_toBase 0
    let := invertible_of_hasRank (hu i).1
    refine (eq_firstChernTotal ℂ s _ (hu i)).trans ?_
    exact (stageLineChern_pullback_id s D.toBase_zero (M i) (hu i).1
      ((D.baseFiltration M hM 0).lineRank i)).symm
  have hmon (a : Fin m →₀ ℕ) :
      D.eval s M hM (Fin.last m) (monomial a 1) = orderedPowers (fun j => -c j) a := by
    rw [eval, stagePolynomialEval_monomial_one]
    exact congrArg (fun r => orderedPowers r a) (funext fun i => (congrArg Neg.neg (hc' i)).symm)
  have hbase (q : MvPolynomial (Fin (n - 1)) ℤ) :
      D.eval s M hM 0 (C q) = evalOperators (fun k => -u k) q := by
    rw [D.eval_base]
    simp only [hu']
  have h := polynomial_push_of_geometric_moments A hA (fun k => Chow.Group (Y k))
    (D.eval s M hM) (D.push s) (D.pull s) (D.down s) (D.up s)
    (D.down_zero s) (D.up_zero s) (D.down_succ s) (D.up_succ s)
    (D.eval_step_projection s M hM) (D.eval_step_moment s M hM) g
  simpa only [hmon, hbase] using h

end StagePushData

end StageData

end TasepSchubert.Tower
