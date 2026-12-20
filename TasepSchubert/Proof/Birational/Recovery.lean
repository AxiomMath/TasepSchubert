/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Proof.Birational.Flags
import TasepSchubert.Attr
import TasepSchubert.Proof.Birational.RowChoice
import TasepSchubert.Proof.Tower.Indices
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Recovering the flag at a point of the incidence

The row choices of Proposition 5.1 give a pair for which all the successive kernels have
exactly the required dimensions. At any such pair the flag is unique over the matrix tuple.
-/

public section

namespace TasepSchubert.Birational

open Module Submodule MatrixLocus Tower

/-- The subspace annihilated by a row is the largest flag step imposing a condition on it. -/
private noncomputable def rowCondition {n m : ℕ} (a : ExtractionData n m)
    (W : TowerFlag n m a.b (lambdaIndex a)) (p : ℕ) : Submodule ℂ (ShiftSpace n m) :=
  ⨆ j : {j : Fin m // p < n - 1 - a.d j}, W.space j.val.succ

/-- If some step constrains the row, the corresponding sum is its last constraining step. -/
private theorem rowCondition_eq {n m : ℕ} {a : ExtractionData n m}
    (W : TowerFlag n m a.b (lambdaIndex a)) {p : ℕ} {j : Fin m} (hj : p < n - 1 - a.d j) :
    ∃ l : Fin m, j ≤ l ∧ p < n - 1 - a.d l ∧ rowCondition a W p = W.space l.succ := by
  classical
  let S := Finset.univ.filter fun i : Fin m ↦ p < n - 1 - a.d i
  have hjS : j ∈ S := by simp [S, hj]
  let l := S.max' ⟨j, hjS⟩
  have hlS : l ∈ S := Finset.max'_mem _ _
  have hl : p < n - 1 - a.d l := (Finset.mem_filter.mp hlS).2
  refine ⟨l, Finset.le_max' _ _ hjS, hl, ?_⟩
  unfold rowCondition
  apply le_antisymm
  · exact iSup_le fun i ↦ W.mono (Fin.succ_le_succ_iff.mpr
      (Finset.le_max' _ _ (by simp [S, i.property])))
  · exact le_iSup (fun i : {i : Fin m // p < n - 1 - a.d i} ↦ W.space i.val.succ) ⟨l, hl⟩

/-- Encode linear functionals on the shift space as rows of a matrix tuple. -/
private def tupleOfRows {n m : ℕ} (X : ℕ → Module.Dual ℂ (ShiftSpace n m)) :
    MatrixTuple n m :=
  fun l p k ↦ X p.val (Pi.single (l, k) 1)

/-- Evaluation of one row of the encoded matrix tuple recovers the input functional. -/
private theorem tupleOfRows_apply {n m a : ℕ} (X : ℕ → Module.Dual ℂ (ShiftSpace n m))
    (v : ShiftSpace n m) (p : {p : Fin (n - 1) // p.val < a}) :
    matrixRows (tupleOfRows X) a v p = X p.val.val v := by
  classical
  rw [matrixRows, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  rw [LinearMap.pi_apply_eq_sum_univ (X p.val.val) v]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_eq_mul, mul_comm]
  unfold tupleOfRows
  congr 2
  funext k
  simp [Pi.single_apply, eq_comm]

/-- There is an incidence pair for which all successive kernels recover the flag. -/
@[tasep_schubert "lem_birational_recovery_pair"]
theorem exists_recovery_pair {n m : ℕ} (a : ExtractionData n m) (ha : a.Valid) :
    ∃ (M : MatrixTuple n m) (W : TowerFlag n m a.b (lambdaIndex a)),
      (M, W) ∈ incidenceZ a.b a.d (lambdaIndex a) ∧
      ∀ j : Fin m, W.space j.succ = recoverySpace M (n - 1 - a.d j) (flagBound W j) := by
  classical
  obtain ⟨W, hdim, hint⟩ := exists_flag_with_small_intersections a ha
  let D p := (rowCondition a W p).dualAnnihilator
  let F (j : Fin m) := (flagBound W j).subtype.dualMap
  let hi j := n - 1 - a.d j
  let lo j := n - 1 - a.b j
  let := CharZero.infinite ℂ
  obtain ⟨X, hX, hspan⟩ := exists_rows_of_finrank D F lo hi (n - 1) (fun _ ↦ Nat.sub_le ..)
    (fun j p hp hj ↦ by
      obtain ⟨l, hjl, hl, he⟩ := rowCondition_eq W hj
      have hr := finrank_restricted_annihilator (flagBound W j) (W.space l.succ)
      have hd := hint j l hjl
      have hdmono := incoming_monotone a ha.1 hjl
      have hdb := incoming_le_width a ha.1 j
      rw [inf_comm] at hr
      change p + 1 - lo j ≤ finrank ℂ (map (F j) (D p))
      unfold D F
      rw [he]
      rw [hdim j] at hr
      have hwidth := ha.2 j
      change p < n - 1 - a.d l at hl
      change lo j ≤ p at hp
      dsimp [lo] at hp ⊢
      omega)
  let M := tupleOfRows X
  have hkill (j : Fin m) (p : ℕ) (hp : p < hi j)
      (v : ShiftSpace n m) (hv : v ∈ W.space j.succ) : X p v = 0 := by
    have hx := (mem_dualAnnihilator (X p)).mp (hX p)
    apply hx
    exact (le_iSup (fun l : {i : Fin m // p < hi i} ↦ W.space l.val.succ) ⟨j, hp⟩) hv
  have hinc : (M, W) ∈ incidenceZ a.b a.d (lambdaIndex a) := by
    intro j v hv
    apply LinearMap.mem_ker.mpr
    funext p
    exact (tupleOfRows_apply X v p).trans (hkill j p.val.val p.property v hv)
  refine ⟨M, W, hinc, fun j ↦ ?_⟩
  let B := flagBound W j
  let Q := recoverySpace M (hi j) B
  have hWQ : W.space j.succ ≤ Q := by
    unfold Q B recoverySpace flagBound
    exact le_inf (W.le_bound j) (hinc j)
  have hQB : Q ≤ B := inf_le_left
  let S := rowSpan (F j) X (lo j) (hi j)
  have hle : Q.comap B.subtype ≤ S.dualCoannihilator := by
    rw [← le_dualAnnihilator_iff_le_dualCoannihilator]
    unfold S rowSpan
    apply span_le.mpr
    rintro _ ⟨p, _, hp, rfl⟩
    apply (mem_dualAnnihilator _).mpr
    intro v hv
    change X p v.val = 0
    have hp' : p < n - 1 := hp.trans_le (Nat.sub_le ..)
    exact (tupleOfRows_apply X v.val ⟨⟨p, hp'⟩, hp⟩).symm.trans
      (congrFun (LinearMap.mem_ker.mp (show v.val ∈ (LinearMap.ker (matrixRows M (hi j)))
        from (show v.val ∈ Q from hv).2)) ⟨⟨p, hp'⟩, hp⟩)
  have hr := Subspace.finrank_add_finrank_dualCoannihilator_eq S
  change finrank ℂ (rowSpan (F j) X (lo j) (hi j)) + _ = finrank ℂ B at hr
  rw [hspan j, hdim j] at hr
  have hq := finrank_mono hle
  rw [(comapSubtypeEquivOfLe hQB).finrank_eq] at hq
  have hdb := incoming_le_width a ha.1 j
  have hb := ha.2 j
  apply (Submodule.eq_of_le_of_finrank_le hWQ ?_)
  rw [W.dim]
  have he : hi j - lo j = a.b j - a.d j := by
    change n - 1 - a.d j - (n - 1 - a.b j) = _
    omega
  rw [he, Nat.add_comm (j.val + 1)] at hr
  exact hq.trans_eq (Nat.add_left_cancel hr)

/-- A flag satisfying the successive kernel formula is the only incidence flag over that tuple. -/
theorem flag_unique_of_recovery {n m : ℕ} (a : ExtractionData n m) {M : MatrixTuple n m}
    {W W' : TowerFlag n m a.b (lambdaIndex a)}
    (hw : ∀ j : Fin m, W.space j.succ = recoverySpace M (n - 1 - a.d j) (flagBound W j))
    (hW' : (M, W') ∈ incidenceZ a.b a.d (lambdaIndex a)) : W' = W := by
  suffices h : W'.space = W.space by cases W; cases W'; cases h; rfl
  funext i
  refine Fin.strong_induction_on (fun i ih ↦ ?_) i
  refine Fin.cases (fun _ ↦ W'.zero.trans W.zero.symm) (fun j hj ↦ ?_) i ih
  rw [hw j]
  apply Submodule.eq_of_le_of_finrank_le
  · have he : W'.space (lambdaIndex a j) = W.space (lambdaIndex a j) :=
      hj _ (Nat.lt_succ_of_le (Nat.sub_le ..))
    have h := W'.le_bound j
    rw [he] at h
    unfold flagBound recoverySpace
    exact le_inf h (hW' j)
  · rw [← hw j, W.dim, W'.dim]

end TasepSchubert.Birational
