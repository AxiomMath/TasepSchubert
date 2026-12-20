/-
Copyright (c) 2026 TasepSchubert Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TasepSchubert Contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import TasepSchubert.Defs.Residue
public import TasepSchubert.Definitions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Sym.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring

/-!
# The complete homogeneous polynomials of the small residue

Finite polynomial identities used in the worked examples.
-/

public section

noncomputable section

open MvPolynomial
open scoped BigOperators

namespace TasepSchubert.Examples

/-- Evaluate a complete homogeneous polynomial by multiplying the roots in each multiset. -/
private theorem eval_hsymm_multisets {σ A : Type*} [Fintype σ] [DecidableEq σ] [CommSemiring A]
    (a : σ → A) (d : ℕ) :
    eval a (hsymm σ A d) = ∑ s : Sym σ d, ((s : Multiset σ).map a).prod := by
  simp [hsymm, map_multiset_prod, Multiset.map_map]

/-- Split the terms of `h_(d+1)` according to whether they use the last root. Terms that do
use it are in bijection with all terms of `h_d`, by deleting one copy of that root. -/
theorem eval_hsymm_fin_succ {A : Type*} [CommSemiring A] (n d : ℕ) (a : Fin n.succ → A) :
    eval a (hsymm (Fin n.succ) A d.succ) =
      eval (fun i : Fin n => a i.castSucc) (hsymm (Fin n) A d.succ) +
        a (Fin.last n) * eval a (hsymm (Fin n.succ) A d) := by
  simp only [eval_hsymm_multisets]
  let last := (finSuccEquivLast (n := n)).symm
  let e := (symOptionSuccEquiv (α := Fin n) (n := d)).symm.trans (Sym.equivCongr last)
  have hinl (s : Sym (Option (Fin n)) d) : e (Sum.inl s) = last none ::ₛ s.map last := by
    change (SymOptionSuccEquiv.decode (Sum.inl s)).map last = _
    rw [SymOptionSuccEquiv.decode_inl, Sym.map_cons]
  have hinr (s : Sym (Fin n) d.succ) : e (Sum.inr s) = (s.map some).map last := by
    change (SymOptionSuccEquiv.decode (Sum.inr s)).map last = _
    rw [SymOptionSuccEquiv.decode_inr]
    rfl
  calc
    _ = ∑ s, ((e s : Multiset (Fin n.succ)).map a).prod :=
      (Fintype.sum_equiv e _ _ fun _ => rfl).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp only [hinl, hinr, Sym.coe_cons, Sym.coe_map, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_map, Function.comp_def, last, finSuccEquivLast_symm_none,
        finSuccEquivLast_symm_some, ← Finset.mul_sum]
      rw [add_comm]
      congr 2
      refine Fintype.sum_equiv (Sym.equivCongr (n := d) last) _ _ fun s => ?_
      simp only [Sym.equivCongr_apply, Sym.coe_map, Multiset.map_map, Function.comp_def]
      rfl

private theorem eval_hsymm_roots_succ (n d : ℕ) :
    eval (fun k : Fin n.succ => uVar (k.val + 1)) (hsymm (Fin n.succ) R d.succ) =
      eval (fun k : Fin n => uVar (k.val + 1)) (hsymm (Fin n) R d.succ) +
        uVar (n + 1) * eval (fun k : Fin n.succ => uVar (k.val + 1)) (hsymm (Fin n.succ) R d) :=
  eval_hsymm_fin_succ n d _

private theorem eval_hsymm_fin_zero_succ (d : ℕ) :
    eval (fun k : Fin 0 => uVar (k.val + 1)) (hsymm (Fin 0) R d.succ) = 0 := by
  rw [eval_hsymm_multisets, Fintype.sum_empty]

local macro "compute_hsymm" : tactic => `(tactic|
  (simp only [eval_hsymm_roots_succ, eval_hsymm_fin_zero_succ, hsymm_zero, map_one,
    Nat.reduceAdd, zero_add, mul_one]
   ring))

/-- The degree-two complete homogeneous polynomial in two roots. -/
theorem hm22 : eval (fun k : Fin 2 => uVar (k.val + 1)) (hsymm (Fin 2) R 2) =
    uVar 1 ^ 2 + uVar 1 * uVar 2 + uVar 2 ^ 2 := by
  compute_hsymm

/-- The degree-three complete homogeneous polynomial in two roots. -/
theorem hm23 : eval (fun k : Fin 2 => uVar (k.val + 1)) (hsymm (Fin 2) R 3) =
    uVar 1 ^ 3 + uVar 1 ^ 2 * uVar 2 + uVar 1 * uVar 2 ^ 2 + uVar 2 ^ 3 := by
  compute_hsymm

/-- The degree-four complete homogeneous polynomial in two roots. -/
theorem hm24 : eval (fun k : Fin 2 => uVar (k.val + 1)) (hsymm (Fin 2) R 4) =
    uVar 1 ^ 4 + uVar 1 ^ 3 * uVar 2 + uVar 1 ^ 2 * uVar 2 ^ 2 +
      uVar 1 * uVar 2 ^ 3 + uVar 2 ^ 4 := by
  compute_hsymm

/-- The degree-two complete homogeneous polynomial in three roots. -/
theorem hm32 : eval (fun k : Fin 3 => uVar (k.val + 1)) (hsymm (Fin 3) R 2) =
    uVar 1 ^ 2 + uVar 1 * uVar 2 + uVar 1 * uVar 3 + uVar 2 ^ 2 + uVar 2 * uVar 3 +
      uVar 3 ^ 2 := by
  compute_hsymm

/-- The degree-three complete homogeneous polynomial in three roots. -/
theorem hm33 : eval (fun k : Fin 3 => uVar (k.val + 1)) (hsymm (Fin 3) R 3) =
    uVar 1 ^ 3 + uVar 1 ^ 2 * uVar 2 + uVar 1 ^ 2 * uVar 3 + uVar 1 * uVar 2 ^ 2 +
      uVar 1 * uVar 2 * uVar 3 + uVar 1 * uVar 3 ^ 2 + uVar 2 ^ 3 + uVar 2 ^ 2 * uVar 3 +
      uVar 2 * uVar 3 ^ 2 + uVar 3 ^ 3 := by
  compute_hsymm

/-- The degree-four complete homogeneous polynomial in three roots. -/
theorem hm34 : eval (fun k : Fin 3 => uVar (k.val + 1)) (hsymm (Fin 3) R 4) =
    uVar 1 ^ 4 + uVar 1 ^ 3 * uVar 2 + uVar 1 ^ 3 * uVar 3 + uVar 1 ^ 2 * uVar 2 ^ 2 +
      uVar 1 ^ 2 * uVar 2 * uVar 3 + uVar 1 ^ 2 * uVar 3 ^ 2 + uVar 1 * uVar 2 ^ 3 +
      uVar 1 * uVar 2 ^ 2 * uVar 3 + uVar 1 * uVar 2 * uVar 3 ^ 2 + uVar 1 * uVar 3 ^ 3 +
      uVar 2 ^ 4 + uVar 2 ^ 3 * uVar 3 + uVar 2 ^ 2 * uVar 3 ^ 2 + uVar 2 * uVar 3 ^ 3 +
      uVar 3 ^ 4 := by
  compute_hsymm

/-- The degree-two complete homogeneous polynomial in four roots. -/
theorem hm42 : eval (fun k : Fin 4 => uVar (k.val + 1)) (hsymm (Fin 4) R 2) =
    uVar 1 ^ 2 + uVar 1 * uVar 2 + uVar 1 * uVar 3 + uVar 1 * uVar 4 + uVar 2 ^ 2 +
      uVar 2 * uVar 3 + uVar 2 * uVar 4 + uVar 3 ^ 2 + uVar 3 * uVar 4 + uVar 4 ^ 2 := by
  compute_hsymm

/-- The degree-one complete homogeneous polynomials needed for the residues. -/
theorem hm1 :
    eval (fun k : Fin 2 => uVar (k.val + 1)) (hsymm (Fin 2) R 1) = uVar 1 + uVar 2 ∧
    eval (fun k : Fin 3 => uVar (k.val + 1)) (hsymm (Fin 3) R 1) = uVar 1 + uVar 2 + uVar 3 ∧
    eval (fun k : Fin 4 => uVar (k.val + 1)) (hsymm (Fin 4) R 1) =
      uVar 1 + uVar 2 + uVar 3 + uVar 4 := by
  simp [hsymm_one, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]

end TasepSchubert.Examples
