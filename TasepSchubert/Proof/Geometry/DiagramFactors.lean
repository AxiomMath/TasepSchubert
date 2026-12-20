/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import TasepSchubert.Defs.Inputs
public import TasepSchubert.Definitions
public import TasepSchubert.Proof.Geometry.IncidenceChern
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Set.Defs
import TasepSchubert.Bridge.FirstChernOperator
import TasepSchubert.Defs.Schubert
import TasepSchubert.Proof.Tower.GeometricMoment
import TasepSchubert.Proof.Symmetry.EtaProduct
import TasepSchubert.Proof.Symmetry.Maximality

/-!
# The multiplicity diagrams of the canonical factor

The superlevel sets of the actual exponents of `η_w` are Young diagrams in the
staircase. The product of their rate polynomials, counting repeated diagrams,
is `η_w`. In the diagram version of the incidence filtration the prefix flag
is the second flag, and the successive lines belong to the first flag.
-/

@[expose] public noncomputable section

namespace TasepSchubert.Geometry

open Finset

/-- The number of nonempty superlevels of the exponent array of `η_w`. -/
def etaDiagramHeight {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ := etaExponent w 1 1

/-- The zero-based columns of row `p` in diagram `l`, whose threshold is `l + 1`. -/
def etaDiagramColumns {n : ℕ} (w : Equiv.Perm (Fin n)) (l : ℕ) (p : Fin (n - 1)) : Finset ℕ :=
  (range (n - 1)).filter fun k => l < etaExponent w (p.val + 1) (k + 1)

/-- The length of row `p` of the multiplicity superlevel `l + 1`. -/
def etaDiagramRowLength {n : ℕ} (w : Equiv.Perm (Fin n)) (l : ℕ) (p : Fin (n - 1)) : ℕ :=
  (etaDiagramColumns w l p).card

/-- The paper's maximality and reverse-complement argument gives antitonicity on the
whole positive alphabet: beyond its displayed range the larger-index exponent is zero. -/
theorem etaExponent_antitone_of_maximality (hkw : KimWilliamsMonomial) {n : ℕ}
    (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) :
    (∀ k : ℕ, AntitoneOn (fun p => etaExponent w p k) (Set.Ici 1)) ∧
    (∀ p : ℕ, AntitoneOn (etaExponent w p) (Set.Ici 1)) := by
  obtain ⟨h₁, h₂⟩ := lem_eta_of_maximality hkw hn w
  constructor
  · intro k p hp q _ hpq
    change 1 ≤ p at hp
    by_cases h : q < n ∧ 1 ≤ k ∧ k < n
    · exact h₁ p q k hp hpq h.1 h.2.1 h.2.2
    · have hout : ¬ (0 < q ∧ 0 < k ∧ q + k ≤ n) := by omega
      have hz : etaExponent w q k = 0 := by rw [etaExponent, ite_eq_right hout]
      change etaExponent w q k ≤ etaExponent w p k
      rw [hz]
      exact Nat.zero_le _
  · intro p k hk l _ hkl
    change 1 ≤ k at hk
    by_cases h : 1 ≤ p ∧ p < n ∧ l < n
    · exact h₂ p k l h.1 h.2.1 hk hkl h.2.2
    · have hout : ¬ (0 < p ∧ 0 < l ∧ p + l ≤ n) := by omega
      have hz : etaExponent w p l = 0 := by rw [etaExponent, ite_eq_right hout]
      rw [hz]
      exact Nat.zero_le _

private theorem etaExponent_le_height (hkw : KimWilliamsMonomial) {n : ℕ}
    (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) (p k : ℕ) :
    etaExponent w (p + 1) (k + 1) ≤ etaDiagramHeight w := by
  have h₁ : 1 ∈ Set.Ici (1 : ℕ) := by simp
  have hp : p + 1 ∈ Set.Ici (1 : ℕ) := Nat.succ_le_succ (Nat.zero_le p)
  have hk : k + 1 ∈ Set.Ici (1 : ℕ) := Nat.succ_le_succ (Nat.zero_le k)
  obtain ⟨hm₁, hm₂⟩ := etaExponent_antitone_of_maximality hkw hn w
  exact (hm₁ (k + 1) h₁ hp hp).trans (hm₂ 1 h₁ hk hk)

/-- A column is present exactly when the actual multiplicity reaches its level. -/
@[simp] theorem mem_etaDiagramColumns {n : ℕ} (w : Equiv.Perm (Fin n)) (l : ℕ)
    (p : Fin (n - 1)) (k : ℕ) :
    k ∈ etaDiagramColumns w l p ↔ l < etaExponent w (p.val + 1) (k + 1) := by
  simp only [etaDiagramColumns, mem_filter, mem_range, and_iff_right_iff_imp]
  intro h
  by_contra! hkn
  have hout : ¬ (0 < p.val + 1 ∧ 0 < k + 1 ∧ (p.val + 1) + (k + 1) ≤ n) := by omega
  rw [etaExponent, ite_eq_right hout] at h
  omega

/-- Every row is an initial segment, by monotonicity in the second positive subscript. -/
theorem etaDiagramColumns_eq_range (hkw : KimWilliamsMonomial) {n : ℕ}
    (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) (l : ℕ) (p : Fin (n - 1)) :
    etaDiagramColumns w l p = range (etaDiagramRowLength w l p) := by
  apply eq_of_subset_of_card_le
  · intro k hk
    rw [mem_range]
    have hsub : range (k + 1) ⊆ etaDiagramColumns w l p := by
      intro j hj
      have hjk : j + 1 ≤ k + 1 := by have := mem_range.mp hj; omega
      have hj' : j + 1 ∈ Set.Ici (1 : ℕ) := by simp
      have hk' : k + 1 ∈ Set.Ici (1 : ℕ) := by simp
      exact (mem_etaDiagramColumns w l p j).mpr ((mem_etaDiagramColumns w l p k).mp hk |>.trans_le
        ((etaExponent_antitone_of_maximality hkw hn w).2 (p.val + 1) hj' hk' hjk))
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    exact hcard
  · rw [card_range]
    rfl

/-- A pair lies in the Young diagram exactly when its exponent reaches the threshold. -/
theorem lt_etaDiagramRowLength_iff (hkw : KimWilliamsMonomial) {n : ℕ}
    (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) (l : ℕ) (p : Fin (n - 1)) (k : ℕ) :
    k < etaDiagramRowLength w l p ↔ l < etaExponent w (p.val + 1) (k + 1) := by
  rw [← mem_range, ← etaDiagramColumns_eq_range hkw hn, mem_etaDiagramColumns]

/-- Successive row lengths decrease, by monotonicity in the first positive subscript. -/
theorem etaDiagramRowLength_antitone (hkw : KimWilliamsMonomial) {n : ℕ}
    (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) (l : ℕ) :
    Antitone (etaDiagramRowLength w l) := by
  intro p q hpq
  apply card_le_card
  intro k hk
  have hp : p.val + 1 ∈ Set.Ici (1 : ℕ) := by simp
  have hq : q.val + 1 ∈ Set.Ici (1 : ℕ) := by simp
  exact (mem_etaDiagramColumns w l p k).mpr ((mem_etaDiagramColumns w l q k).mp hk |>.trans_le
    ((etaExponent_antitone_of_maximality hkw hn w).1 (k + 1) hp hq (Nat.succ_le_succ hpq)))

/-- Row `p` fits inside row `p` of the staircase `(n - 1, n - 2, …, 1)`. -/
theorem etaDiagramRowLength_le_staircase {n : ℕ} (w : Equiv.Perm (Fin n)) (l : ℕ)
    (p : Fin (n - 1)) : etaDiagramRowLength w l p ≤ n - (p.val + 1) := by
  suffices h : etaDiagramColumns w l p ⊆ range (n - (p.val + 1)) by
    simpa only [etaDiagramRowLength, card_range] using card_le_card h
  intro k hk
  rw [mem_etaDiagramColumns] at hk
  rw [mem_range]
  by_contra! h
  have hout : ¬ (0 < p.val + 1 ∧ 0 < k + 1 ∧ (p.val + 1) + (k + 1) ≤ n) := by omega
  rw [etaExponent, ite_eq_right hout] at hk
  omega

/-- The diagram's row length is a permissible step of a rank-`n - 1` flag. -/
theorem etaDiagramRowLength_le {n : ℕ} (w : Equiv.Perm (Fin n)) (l : ℕ)
    (p : Fin (n - 1)) : etaDiagramRowLength w l p ≤ n - 1 :=
  (etaDiagramRowLength_le_staircase w l p).trans (by omega)

/-- The degree cutoff of each row, viewed as an index in the prefix flag. -/
def etaDiagramCutoff {n : ℕ} (w : Equiv.Perm (Fin n)) (l : ℕ) (p : Fin (n - 1)) :
    Fin ((n - 1) + 1) :=
  ⟨etaDiagramRowLength w l p, Nat.lt_succ_of_le (etaDiagramRowLength_le w l p)⟩

/-- The cutoffs for the incidence filtration of a diagram are weakly decreasing. -/
theorem etaDiagramCutoff_antitone (hkw : KimWilliamsMonomial) {n : ℕ}
    (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) (l : ℕ) :
    Antitone (etaDiagramCutoff w l) := etaDiagramRowLength_antitone hkw hn w l

/-- The retained levels are exactly the nonempty multiplicity diagrams. -/
theorem etaDiagram_nonempty_iff (hkw : KimWilliamsMonomial) {n : ℕ}
    (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) (l : ℕ) :
    (∃ p, 0 < etaDiagramRowLength w l p) ↔ l < etaDiagramHeight w := by
  constructor
  · rintro ⟨p, hp⟩
    exact ((lt_etaDiagramRowLength_iff hkw hn w l p 0).mp hp).trans_le
      (etaExponent_le_height hkw hn w _ _)
  · intro hl
    let p : Fin (n - 1) := ⟨0, by omega⟩
    exact ⟨p, (lt_etaDiagramRowLength_iff hkw hn w l p 0).mpr hl⟩

/-- The rate polynomial obtained by multiplying the boxes in one diagram. -/
def etaDiagramFactor {n : ℕ} (w : Equiv.Perm (Fin n)) (l : ℕ) : WeightPoly :=
  ∏ p : Fin (n - 1), ∏ k ∈ range (etaDiagramRowLength w l p), jumpRate (p.val + 1) (k + 1)

private theorem eta_eq_prod_rectangular {n : ℕ} (w : Equiv.Perm (Fin n)) :
    eta w = ∏ p ∈ range (n - 1), ∏ k ∈ range (n - 1),
      jumpRate (p + 1) (k + 1) ^ etaExponent w (p + 1) (k + 1) := by
  rw [Symmetry.eta_eq_prod_jumpRate_pow]
  let S := range (n - 1) ×ˢ range (n - 1)
  let T := S.filter fun a => a.1 + a.2 + 2 ≤ n
  let f (a : ℕ × ℕ) := jumpRate (a.1 + 1) (a.2 + 1) ^ etaExponent w (a.1 + 1) (a.2 + 1)
  calc
    _ = ∏ a ∈ T, f a := by
      refine prod_bij' (fun a _ => (a.1 - 1, a.2 - 1)) (fun a _ => (a.1 + 1, a.2 + 1))
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨p, k⟩ ha
        simp only [T, S, mem_filter, mem_product, mem_range]
        have := mem_schubertRatePairs.mp ha
        omega
      · rintro ⟨p, k⟩ ha
        rw [mem_schubertRatePairs]
        simp only [T, mem_filter] at ha
        omega
      · rintro ⟨p, k⟩ ha
        obtain ⟨hp, hk, _⟩ := mem_schubertRatePairs.mp ha
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      · rintro ⟨p, k⟩ _
        simp
      · rintro ⟨p, k⟩ ha
        obtain ⟨hp, hk, _⟩ := mem_schubertRatePairs.mp ha
        simp [f, show p - 1 + 1 = p by omega, show k - 1 + 1 = k by omega]
    _ = ∏ a ∈ S, f a := by
      apply prod_subset (filter_subset _ _)
      rintro ⟨p, k⟩ ha hT
      have hout : ¬ (0 < p + 1 ∧ 0 < k + 1 ∧ (p + 1) + (k + 1) ≤ n) := by
        simp only [mem_filter, ha, true_and] at hT
        omega
      change jumpRate (p + 1) (k + 1) ^ etaExponent w (p + 1) (k + 1) = 1
      rw [etaExponent, ite_eq_right hout, pow_zero]
    _ = _ := prod_product _ _ f

private theorem jumpRate_pow_eq_prod_levels (hkw : KimWilliamsMonomial) {n : ℕ}
    (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) (p k : ℕ) :
    jumpRate (p + 1) (k + 1) ^ etaExponent w (p + 1) (k + 1) =
      ∏ l ∈ range (etaDiagramHeight w),
        if l < etaExponent w (p + 1) (k + 1) then jumpRate (p + 1) (k + 1) else 1 := by
  have hfilter : ((range (etaDiagramHeight w)).filter fun l =>
      l < etaExponent w (p + 1) (k + 1)) = range (etaExponent w (p + 1) (k + 1)) := by
    ext l
    simp only [mem_range, mem_filter]
    exact ⟨And.right, fun h => ⟨h.trans_le (etaExponent_le_height hkw hn w p k), h⟩⟩
  rw [← prod_filter, hfilter, prod_const, card_range]

/-- The actual canonical factor `η_w` is the product of the rate polynomials of its
nonempty multiplicity superlevels, with repeated diagrams counted separately. -/
theorem eta_eq_prod_diagramFactors (hkw : KimWilliamsMonomial) {n : ℕ}
    (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) :
    eta w = ∏ l ∈ range (etaDiagramHeight w), etaDiagramFactor w l := by
  let f (p k l : ℕ) :=
    if l < etaExponent w (p + 1) (k + 1) then jumpRate (p + 1) (k + 1) else 1
  rw [eta_eq_prod_rectangular]
  simp_rw [jumpRate_pow_eq_prod_levels hkw hn w]
  change (∏ p ∈ range (n - 1), ∏ k ∈ range (n - 1),
    ∏ l ∈ range (etaDiagramHeight w), f p k l) = _
  calc
    _ = ∏ p ∈ range (n - 1), ∏ l ∈ range (etaDiagramHeight w),
          ∏ k ∈ range (n - 1), f p k l := by
      refine prod_congr rfl fun p _ => ?_
      rw [prod_comm]
    _ = ∏ l ∈ range (etaDiagramHeight w), ∏ p ∈ range (n - 1),
          ∏ k ∈ range (n - 1), f p k l := by
      rw [prod_comm]
    _ = _ := by
      refine prod_congr rfl fun l _ => ?_
      rw [prod_range]
      refine prod_congr rfl fun p _ => ?_
      change (∏ k ∈ range (n - 1),
        if l < etaExponent w (p.val + 1) (k + 1) then jumpRate (p.val + 1) (k + 1) else 1) = _
      rw [← prod_filter]
      exact congrArg (fun s : Finset ℕ => ∏ k ∈ s, jumpRate (p.val + 1) (k + 1))
        (etaDiagramColumns_eq_range hkw hn w l p)

section Chern

open AlgebraicGeometry CategoryTheory Bridge Chow Tower
open Stacks.Chow (fieldChowSituation)

universe u

/-- The filtration of a diagram after swapping the two flags: the `p`-th quotient
is the second flag's prefix `E_(ρ_p)` tensored with line `U_p/U_(p-1)`. -/
abbrev EtaDiagramFiltration {n : ℕ} {X : Scheme.{u}} (w : Equiv.Perm (Fin n)) (l : ℕ)
    (U E : MomentFiltration X (n - 1)) :=
  IncidenceChernFiltration
    (fun p => Scheme.Modules.tensorObj (E.obj (etaDiagramCutoff w l p)) (U.line p))
    (etaDiagramRowLength w l)

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
  (s : X ⟶ (fieldChowSituation K).S) [LocallyOfFiniteType s]
  {n : ℕ} (w : Equiv.Perm (Fin n)) (ρ : WeightPoly →+* AddMonoid.End (Chow.Group X))
  (U E : MomentFiltration X (n - 1))
  (hx : ∀ p, letI := invertible_of_hasRank (U.lineRank p)
    ρ (xVar (p.val + 1)) = -firstChernTotal (fieldChowSituation K) s (U.line p))
  (hu : ∀ k, letI := invertible_of_hasRank (E.lineRank k)
    ρ (uVar (k.val + 1)) = -firstChernTotal (fieldChowSituation K) s (E.line k))

include hx hu

/-- The top Chern operator of a diagram bundle's dual is evaluation of its rate polynomial.
This uses the shared incidence calculation with `E` the prefix flag and `U` the line flag. -/
theorem etaDiagram_dualTopChern_eq_factor (l : ℕ) (A : EtaDiagramFiltration w l U E) :
    dualTopChern s (A.obj (Fin.last (n - 1))) (A.rank _) (A.hasRank _) =
      ρ (etaDiagramFactor w l) := by
  let a := etaDiagramRowLength w l
  let Ep (p : Fin (n - 1)) := E.take (a p) (etaDiagramRowLength_le w l p)
  let hQ (p : Fin (n - 1)) := hasRank_tensor_line ((Ep p).rank (Fin.last (a p))) (U.lineRank p)
  let q (p : Fin (n - 1)) : WeightPoly := ∏ k ∈ range (a p), jumpRate (p.val + 1) (k + 1)
  change _ = ρ (∏ p, q p)
  apply A.dualTopChern_eq_prod s ρ hQ q
  intro p
  have hq : q p = ∏ k : Fin (a p), (uVar (k.val + 1) + xVar (p.val + 1)) := by
    change (∏ k ∈ range (a p), jumpRate (p.val + 1) (k + 1)) = _
    rw [prod_range]
    exact prod_congr rfl fun k _ => add_comm _ _
  rw [hq]
  exact dualTopChern_tensor_prefix s ρ (Ep p) (fun k => uVar (k.val + 1)) (xVar (p.val + 1))
    (U.line p) (U.lineRank p) (fun k => hu (k.castLE (etaDiagramRowLength_le w l p)))
    (hx p) (hQ p)

/-- Evaluation of `η_w` is the composition of the dual top Chern operators of all its
nonempty diagram filtrations, in order of increasing level. -/
theorem eta_eval_eq_prod_diagram_dualTopChern (hkw : KimWilliamsMonomial) (hn : 3 ≤ n)
    (A : ∀ l : Fin (etaDiagramHeight w), EtaDiagramFiltration w l.val U E) :
    ρ (eta w) = (List.ofFn fun l : Fin (etaDiagramHeight w) =>
      dualTopChern s ((A l).obj (Fin.last (n - 1))) ((A l).rank _) ((A l).hasRank _)).prod := by
  rw [eta_eq_prod_diagramFactors hkw hn, prod_range, ← List.prod_ofFn, map_list_prod,
    List.map_ofFn]
  congr 2
  funext l
  exact (etaDiagram_dualTopChern_eq_factor s w ρ U E hx hu l.val (A l)).symm

end Chern

end TasepSchubert.Geometry
