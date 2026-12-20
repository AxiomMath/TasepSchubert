/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Incidence
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Logic.Equiv.Basic

/-!
# One-step flag extensions over the complex numbers

The fiber over a partial incidence flag is the projectivization of the next ambient
bound modulo the current top subspace. This is a statement about complex points, not
representability of the relative incidence functor over schemes.
-/

public section

namespace TasepSchubert.Tower

open Module Submodule
open scoped LinearAlgebra.Projectivization

noncomputable section

/-- Subspaces between `A` and `B` correspond to subspaces of `B / A`. -/
private def intervalQuotient {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A B : Submodule K V) (hAB : A ≤ B) :
    {U : Submodule K V // A ≤ U ∧ U ≤ B} ≃ Submodule K (B ⧸ A.comap B.subtype) :=
  let p := A.comap B.subtype
  let e : {U : Submodule K V // A ≤ U ∧ U ≤ B} ≃ Set.Ici p :=
    { toFun := fun U => ⟨U.val.comap B.subtype, comap_mono U.property.1⟩
      invFun := fun U => ⟨U.val.map B.subtype, by
        constructor
        · have h := map_mono (f := B.subtype) U.property
          rwa [map_comap_subtype, inf_eq_right.mpr hAB] at h
        · intro x hx
          obtain ⟨y, _, rfl⟩ := mem_map.mp hx
          exact y.property⟩
      left_inv := fun U => Subtype.ext (by
        exact (map_comap_subtype _ _).trans (inf_eq_right.mpr U.property.2))
      right_inv := fun U => Subtype.ext (comap_map_eq_of_injective B.subtype_injective _) }
  e.trans (comapMkQRelIso p).symm.toEquiv

/-- Dimensions add for the quotient correspondence. -/
private theorem intervalQuotient_finrank {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {A B : Submodule K V} (hAB : A ≤ B)
    (U : {U : Submodule K V // A ≤ U ∧ U ≤ B}) :
    finrank K (intervalQuotient A B hAB U) + finrank K A = finrank K U.val := by
  let p := A.comap B.subtype
  let C := U.val.comap B.subtype
  let f := p.mkQ.comp C.subtype
  have hpC : p ≤ C := comap_mono U.property.1
  have hr : LinearMap.range f = C.map p.mkQ := by
    rw [LinearMap.range_comp, range_subtype]
  have hk : LinearMap.ker f = p.comap C.subtype := by
    rw [LinearMap.ker_comp, ker_mkQ]
  have hA := (comapSubtypeEquivOfLe hAB).finrank_eq
  have hC := (comapSubtypeEquivOfLe U.property.2).finrank_eq
  have hp := (comapSubtypeEquivOfLe hpC).finrank_eq
  have h := f.finrank_range_add_finrank_ker
  rw [hr, hk, hp, hA, hC] at h
  exact h

/-- A subspace of dimension `s + 1` between `A` and `B`, with `dim A = s`, is a line in `B/A`. -/
private def intervalLine {n M s : ℕ} {A B : Submodule ℂ (ShiftSpace n M)}
    (hAB : A ≤ B) (hA : finrank ℂ A = s) :
    {U : Submodule ℂ (ShiftSpace n M) // A ≤ U ∧ U ≤ B ∧ finrank ℂ U = s + 1} ≃
      ℙ ℂ (subspaceQuotient B A) := by
  let e := intervalQuotient A B hAB
  let e₁ : {U : Submodule ℂ (ShiftSpace n M) //
      A ≤ U ∧ U ≤ B ∧ finrank ℂ U = s + 1} ≃
      {U : {U : Submodule ℂ (ShiftSpace n M) // A ≤ U ∧ U ≤ B} //
        finrank ℂ U.val = s + 1} :=
    { toFun := fun U => ⟨⟨U.val, U.property.1, U.property.2.1⟩, U.property.2.2⟩
      invFun := fun U => ⟨U.val.val, U.val.property.1, U.val.property.2, U.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine e₁.trans ((e.subtypeEquiv fun U => ?_).trans
    (Projectivization.equivSubmodule ℂ _).symm)
  have h := intervalQuotient_finrank hAB U
  change finrank ℂ U.val = s + 1 ↔ finrank ℂ (intervalQuotient A B hAB U) = 1
  rw [hA] at h
  omega

/-- Reindex the shift schedule on the prefix omitting the last choice, without changing the
ambient degree cutoff. -/
@[expose] def prefixLambda {s : ℕ} (lam : Fin (s + 1) → Fin (s + 2))
    (hlam : ∀ i, (lam i).val ≤ i.val) (i : Fin s) : Fin (s + 1) :=
  (lam i.castSucc).castLT (Nat.lt_succ_of_lt ((hlam _).trans_lt i.isLt))

private theorem prefixLambda_castSucc {s : ℕ} {lam : Fin (s + 1) → Fin (s + 2)}
    {hlam : ∀ i, (lam i).val ≤ i.val} (i : Fin s) :
    (prefixLambda lam hlam i).castSucc = lam i.castSucc := Fin.ext rfl

/-- The earlier subspace used by the last constraint, indexed in the prefix. -/
abbrev lastLambda {s : ℕ} (lam : Fin (s + 1) → Fin (s + 2))
    (hlam : ∀ i, (lam i).val ≤ i.val) : Fin (s + 1) :=
  (lam (Fin.last s)).castLT (Nat.lt_succ_of_le (hlam (Fin.last s)))

/-- The complex-point fiber of forgetting the last choice of an incidence flag. -/
abbrev flagFiber {n M s : ℕ} {b : Fin (s + 1) → ℕ} {lam : Fin (s + 1) → Fin (s + 2)}
    (hlam : ∀ i, (lam i).val ≤ i.val)
    (W : TowerFlag n M (b ∘ Fin.castSucc) (prefixLambda lam hlam)) :=
  {U : TowerFlag n M b lam // ∀ i : Fin (s + 1), U.space i.castSucc = W.space i}

/-- The paper's final bound, formed using only the already chosen flag. -/
abbrev nextBound {n M s : ℕ} {b : Fin (s + 1) → ℕ} {lam : Fin (s + 1) → Fin (s + 2)}
    {hlam : ∀ i, (lam i).val ≤ i.val}
    (W : TowerFlag n M (b ∘ Fin.castSucc) (prefixLambda lam hlam)) :=
  towerBound (b (Fin.last s)) (W.space (lastLambda lam hlam))

private theorem flag_ext {n M s : ℕ} {b : Fin s → ℕ} {lam : Fin s → Fin (s + 1)}
    {U W : TowerFlag n M b lam} (h : U.space = W.space) : U = W := by
  cases U
  cases W
  cases h
  rfl

/-- A point in the final fiber is determined by its top subspace, which may be any
subspace of dimension `s + 1` between the previous top and the next bound. -/
private def fiberInterval {n M s : ℕ} {b : Fin (s + 1) → ℕ}
    {lam : Fin (s + 1) → Fin (s + 2)}
    (hlam : ∀ i, (lam i).val ≤ i.val)
    (W : TowerFlag n M (b ∘ Fin.castSucc) (prefixLambda lam hlam)) :
    flagFiber hlam W ≃
      {U : Submodule ℂ (ShiftSpace n M) //
        W.space (Fin.last s) ≤ U ∧ U ≤ nextBound W ∧ finrank ℂ U = s + 1} := by
  let extend (U : Submodule ℂ (ShiftSpace n M)) (hW : W.space (Fin.last s) ≤ U)
      (hU : U ≤ nextBound W) (hr : finrank ℂ U = s + 1) : TowerFlag n M b lam :=
    { space := Fin.lastCases U W.space
      zero := by
        rw [show (0 : Fin (s + 2)) = (0 : Fin (s + 1)).castSucc by ext; simp,
          Fin.lastCases_castSucc, W.zero]
      mono := by
        intro i j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · refine Fin.lastCases (fun _ => le_rfl) (fun i _ => ?_) i
          simpa only [Fin.lastCases_castSucc, Fin.lastCases_last] using
            (W.mono (Fin.le_last i)).trans hW
        · refine Fin.lastCases (fun h => ?_) (fun i h => ?_) i
          · exact False.elim ((not_le_of_gt (Fin.castSucc_lt_last j)) h)
          · simpa only [Fin.lastCases_castSucc] using W.mono (show i ≤ j from h)
      dim := by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.lastCases_last]
          exact hr
        · rw [Fin.lastCases_castSucc]
          exact W.dim j
      le_bound := by
        intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [show (Fin.last s).succ = Fin.last (s + 1) from rfl, Fin.lastCases_last,
            ← show (lastLambda lam hlam).castSucc = lam (Fin.last s) from Fin.ext rfl,
            Fin.lastCases_castSucc]
          exact hU
        · rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl,
            ← prefixLambda_castSucc (hlam := hlam) i, Fin.lastCases_castSucc,
            Fin.lastCases_castSucc]
          exact W.le_bound i }
  refine
    { toFun := fun U => ⟨U.val.space (Fin.last (s + 1)), ?_, ?_, U.val.dim _⟩
      invFun := fun U => ⟨extend U.val U.property.1 U.property.2.1 U.property.2.2, by
        intro i
        change Fin.lastCases U.val W.space i.castSucc = W.space i
        rw [Fin.lastCases_castSucc]⟩
      left_inv := ?_
      right_inv := fun U => by
        apply Subtype.ext
        change Fin.lastCases U.val W.space (Fin.last (s + 1)) = U.val
        exact Fin.lastCases_last .. }
  · rw [← U.property (Fin.last s)]
    exact U.val.mono (Fin.le_last _)
  · have h := U.val.le_bound (Fin.last s)
    rw [← show (lastLambda lam hlam).castSucc = lam (Fin.last s) from Fin.ext rfl,
      U.property (lastLambda lam hlam)] at h
    exact h
  · intro U
    apply Subtype.ext
    apply flag_ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.lastCases (U.val.space (Fin.last (s + 1))) W.space (Fin.last (s + 1)) =
        U.val.space (Fin.last (s + 1))
      rw [Fin.lastCases_last]
    · change Fin.lastCases (U.val.space (Fin.last (s + 1))) W.space j.castSucc =
        U.val.space j.castSucc
      rw [Fin.lastCases_castSucc, U.property j]

/-- The fiber of forgetting the final step on complex points is the space of lines in the
last ambient bound modulo the previous top subspace. -/
def pointFiberEquiv {n M s : ℕ} {b : Fin (s + 1) → ℕ} {lam : Fin (s + 1) → Fin (s + 2)}
    (hlam : ∀ i, (lam i).val ≤ i.val)
    (W : TowerFlag n M (b ∘ Fin.castSucc) (prefixLambda lam hlam))
    (hW : W.space (Fin.last s) ≤ nextBound W) :
    flagFiber hlam W ≃ ℙ ℂ (subspaceQuotient (nextBound W) (W.space (Fin.last s))) :=
  (fiberInterval hlam W).trans (intervalLine hW (W.dim (Fin.last s)))

private theorem degreeFlag_zero_mono {n M a b : ℕ} (hab : a ≤ b) :
    degreeFlag n M 0 a ≤ degreeFlag n M 0 b := by
  intro x hx
  exact Pi.mem_spanSubset_iff.mpr fun i hi =>
    Pi.mem_spanSubset_iff.mp hx i fun h => hi ⟨h.1, h.2.trans_le hab⟩

/-- The bounds are nested when the widths and the shift indices are nondecreasing. -/
theorem previous_le_nextBound {n M s : ℕ} {b : Fin (s + 1) → ℕ}
    {lam : Fin (s + 1) → Fin (s + 2)} (hlam : ∀ i, (lam i).val ≤ i.val)
    (hb : Monotone b) (hl : Monotone lam)
    (W : TowerFlag n M (b ∘ Fin.castSucc) (prefixLambda lam hlam)) :
    W.space (Fin.last s) ≤ nextBound W := by
  cases s with
  | zero =>
    rw [show Fin.last 0 = (0 : Fin 1) from rfl, W.zero]
    exact bot_le
  | succ s =>
    have hlast : (Fin.last s).succ = Fin.last (s + 1) := Fin.ext rfl
    rw [← hlast]
    refine (W.le_bound (Fin.last s)).trans (sup_le_sup ?_ ?_)
    · exact degreeFlag_zero_mono (Nat.succ_le_succ (hb (Fin.le_last _)))
    · exact map_mono (W.mono (show prefixLambda lam hlam (Fin.last s) ≤ lastLambda lam hlam
        from hl (Fin.le_last _)))

/-- The projectivization description with no bound-containment premise: nesting of the
schedule supplies that premise for every prefix flag. -/
def pointFiberEquivOfMonotone {n M s : ℕ} {b : Fin (s + 1) → ℕ}
    {lam : Fin (s + 1) → Fin (s + 2)} (hlam : ∀ i, (lam i).val ≤ i.val)
    (hb : Monotone b) (hl : Monotone lam)
    (W : TowerFlag n M (b ∘ Fin.castSucc) (prefixLambda lam hlam)) :
    flagFiber hlam W ≃ ℙ ℂ (subspaceQuotient (nextBound W) (W.space (Fin.last s))) :=
  pointFiberEquiv hlam W (previous_le_nextBound hlam hb hl W)

/-- Coordinate vectors supported in degrees strictly below `k`. -/
abbrev belowDegree (n M k : ℕ) : Submodule ℂ (ShiftSpace n M) :=
  Pi.spanSubset ℂ {i | i.1.val < k}

private theorem towerBound_le_belowDegree {n M k b : ℕ} {U : Submodule ℂ (ShiftSpace n M)}
    (hU : U ≤ belowDegree n M k) : towerBound b U ≤ belowDegree n M (k + 1) := by
  refine sup_le ?_ ?_
  · intro x hx
    refine Pi.mem_spanSubset_iff.mpr fun i hi => Pi.mem_spanSubset_iff.mp hx i ?_
    rintro ⟨h, _⟩
    exact hi (by simp [h])
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    refine Pi.mem_spanSubset_iff.mpr ?_
    rintro ⟨l, c⟩
    refine Fin.cases (fun _ => ?_) (fun l hl => ?_) l
    · simp [shiftT, LinearMap.pi_apply]
    · have h : ¬l.val < k := fun h' => hl (Nat.succ_lt_succ h')
      simpa [shiftT, LinearMap.pi_apply] using Pi.mem_spanSubset_iff.mp (hU hy) (l.castSucc, c) h

/-- At step `i`, the flag has support in degrees strictly smaller than `i`. -/
theorem flag_le_belowDegree {n M s : ℕ} {b : Fin s → ℕ} {lam : Fin s → Fin (s + 1)}
    (hlam : ∀ i, (lam i).val ≤ i.val) (W : TowerFlag n M b lam) (i : Fin (s + 1)) :
    W.space i ≤ belowDegree n M i.val := by
  induction i using Fin.induction with
  | zero => rw [W.zero]; exact bot_le
  | succ i ih =>
    exact (W.le_bound i).trans (towerBound_le_belowDegree ((W.mono (hlam i)).trans ih))

/-- The degree-zero copy of a coordinate prefix has the dimension of that prefix. -/
theorem rank_degreeFlag_zero {n M a : ℕ} (ha : a ≤ n - 1) :
    finrank ℂ (degreeFlag n M 0 a) = a := by
  classical
  let S : Set (Fin (M + 1) × Fin (n - 1)) := {i | i.1 = 0 ∧ i.2.val < a}
  change finrank ℂ (Pi.spanSubset ℂ S) = a
  rw [Pi.dim_spanSubset, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  let e : S ≃ Fin a :=
    { toFun := fun i => ⟨i.val.2.val, i.property.2⟩
      invFun := fun i => ⟨(0, i.castLE ha), rfl, i.isLt⟩
      left_inv := by
        rintro ⟨⟨l, i⟩, hl, _⟩
        change l = 0 at hl
        subst l
        rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin a)

private theorem rank_shift_image {n M k : ℕ} {U : Submodule ℂ (ShiftSpace n M)}
    (hk : k ≤ M) (hU : U ≤ belowDegree n M k) :
    finrank ℂ (U.map (shiftT n M)) = finrank ℂ U := by
  let f := (shiftT n M).comp U.subtype
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext i
    obtain ⟨l, c⟩ := i
    refine Fin.lastCases ?_ (fun l => ?_) l
    · have h : ¬(Fin.last M).val < k := Nat.not_lt_of_ge hk
      exact (Pi.mem_spanSubset_iff.mp (hU x.property) (Fin.last M, c) h).trans
        (Pi.mem_spanSubset_iff.mp (hU y.property) (Fin.last M, c) h).symm
    · simpa [f, shiftT, LinearMap.pi_apply] using congrFun hxy (l.succ, c)
  have hr : LinearMap.range f = U.map (shiftT n M) := by
    rw [LinearMap.range_comp, range_subtype]
  rw [← hr]
  exact (LinearEquiv.ofInjective f hf).finrank_eq.symm

private theorem degreeFlag_disjoint_shift {n M a : ℕ} (U : Submodule ℂ (ShiftSpace n M)) :
    Disjoint (degreeFlag n M 0 a) (U.map (shiftT n M)) := by
  rw [disjoint_iff]
  apply le_antisymm _ bot_le
  intro x hx
  apply (mem_bot ℂ).mpr
  funext i
  by_cases hi : i.1 = 0
  · obtain ⟨y, _, rfl⟩ := mem_map.mp hx.2
    obtain ⟨l, c⟩ := i
    change l = 0 at hi
    subst l
    simp [shiftT, LinearMap.pi_apply]
  · exact Pi.mem_spanSubset_iff.mp hx.1 i fun h => hi h.1

/-- The next quotient has dimension `b + 1 + λ - s`, where `s` is the length of the
prefix. For an extraction schedule `λ = s - d` and `d ≤ b`, this is `b + 1 - d`. -/
theorem nextQuotient_finrank {n M s : ℕ} {b : Fin (s + 1) → ℕ}
    {lam : Fin (s + 1) → Fin (s + 2)} (hlam : ∀ i, (lam i).val ≤ i.val)
    (W : TowerFlag n M (b ∘ Fin.castSucc) (prefixLambda lam hlam))
    (hW : W.space (Fin.last s) ≤ nextBound W) (hs : s ≤ M)
    (hb : b (Fin.last s) + 1 ≤ n - 1) :
    finrank ℂ (subspaceQuotient (nextBound W) (W.space (Fin.last s))) =
      b (Fin.last s) + 1 + (lam (Fin.last s)).val - s := by
  let l := lastLambda lam hlam
  let U := W.space l
  have hdeg := flag_le_belowDegree (fun i : Fin s => hlam i.castSucc) W l
  have hshift := rank_shift_image ((hlam (Fin.last s)).trans hs) hdeg
  rw [W.dim l] at hshift
  have hB : finrank ℂ (nextBound W) = b (Fin.last s) + 1 + l.val := by
    change finrank ℂ ↥(degreeFlag n M 0 (b (Fin.last s) + 1) ⊔ U.map (shiftT n M)) = _
    have h := (degreeFlag n M 0 (b (Fin.last s) + 1)).finrank_sup_add_finrank_inf_eq
      (U.map (shiftT n M))
    rw [(degreeFlag_disjoint_shift U).eq_bot, finrank_bot, add_zero,
      rank_degreeFlag_zero hb, hshift] at h
    exact h
  have h := (comap (nextBound W).subtype (W.space (Fin.last s))).finrank_quotient_add_finrank
  rw [(comapSubtypeEquivOfLe hW).finrank_eq, W.dim (Fin.last s), hB] at h
  exact Nat.eq_sub_of_add_eq h

/-- Writing the last shift index as `s - d` gives the paper's quotient dimension
`b - d + 1`, so its projectivization has projective dimension `b - d`. -/
theorem nextQuotient_finrank_of_lambda {n M s d : ℕ} {b : Fin (s + 1) → ℕ}
    {lam : Fin (s + 1) → Fin (s + 2)} (hlam : ∀ i, (lam i).val ≤ i.val)
    (W : TowerFlag n M (b ∘ Fin.castSucc) (prefixLambda lam hlam))
    (hW : W.space (Fin.last s) ≤ nextBound W) (hs : s ≤ M)
    (hb : b (Fin.last s) + 1 ≤ n - 1) (hds : d ≤ s) (hdb : d ≤ b (Fin.last s))
    (hlast : (lam (Fin.last s)).val = s - d) :
    finrank ℂ (subspaceQuotient (nextBound W) (W.space (Fin.last s))) =
      b (Fin.last s) - d + 1 := by
  rw [nextQuotient_finrank hlam W hW hs hb, hlast]
  omega

end

end TasepSchubert.Tower
