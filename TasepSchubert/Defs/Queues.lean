/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.PowersetCard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Defs

/-!
# Multiline queues

Rows are numbered top to bottom and columns right to left. An index in `Fin` is one less than
its paper subscript, so a rightward step **subtracts** one modulo the number of columns.
The arguments `x` and `t` of the weight functions take literal one-based subscripts.
-/

@[expose] public section

namespace TasepSchubert

/-- An array with `n - 1` rows and `n` columns, with `r` balls in paper row `r`. -/
abbrev MultilineQueue (n : ℕ) := ∀ r : Fin (n - 1), Set.powersetCard (Fin n) (r.val + 1)

namespace MultilineQueue

variable {n k : ℕ}

/-- The columns occupied by balls in a row. -/
def balls (Q : MultilineQueue n) (r : Fin (n - 1)) : Finset (Fin n) := (Q r).val

/-- The occupied columns of a prefix of the labels, indexed by their distinct positions. -/
def used (placed : Fin k ↪ Fin n) : Finset (Fin n) := Finset.univ.map placed

/-- Before all labels are placed, a search can reach an unlabelled ball. -/
theorem existsFree (s : Finset (Fin n)) (placed : Fin k ↪ Fin n)
    (h : k < s.card) (start : Fin n) : ∃ d : Fin n, start - d ∈ s \ used placed := by
  have hc : (used placed).card = k := by simp [used]
  obtain ⟨c, hc₁, hc₂⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc ▸ h)
  let _ := start.neZero
  exact ⟨start - c, by rw [sub_sub_cancel]; exact Finset.mem_sdiff.mpr ⟨hc₁, hc₂⟩⟩

/-- Adjoin the column of a new label, distinct from the columns already used. -/
def appendColumn (placed : Fin k ↪ Fin n) (c : Fin n) (hc : c ∉ used placed) :
    Fin (k + 1) ↪ Fin n where
  toFun := Fin.snoc placed c
  inj' := by
    have hne (i : Fin k) : placed i ≠ c := fun hi =>
      hc (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)
    intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · simpa using fun h => (hne j h.symm).elim
    · simpa using fun h => (hne i h).elim
    · simpa only [Fin.snoc_castSucc, Fin.castSucc_inj] using
        fun h => placed.injective h

/-- The first index satisfying a decidable predicate known to have a witness. -/
def firstIndex (p : Fin n → Prop) [DecidablePred p] (h : ∃ i, p i) : {i // p i} := by
  refine ⟨(Fin.find? fun i => decide (p i)).get ?_, ?_⟩
  · simp [Fin.find?_decide_eq_dite, h]
  · exact (Fin.find?_decide_get_eq_find h).symm ▸ Fin.find_spec h

/-- The executable search agrees with the least-witness specification. -/
theorem firstIndex_val (p : Fin n → Prop) [DecidablePred p] (h : ∃ i, p i) :
    (firstIndex p h).val = Fin.find p h := by
  apply Option.some.inj
  unfold firstIndex
  rw [Option.some_get, Fin.find?_decide_eq_dite, dite_eq_left h]

/-- The column found by the cyclic search, initially checking the starting column itself. -/
def nextColumn (s : Finset (Fin n)) (placed : Fin k ↪ Fin n) (h : k < s.card)
    (start : Fin n) : {c // c ∈ s ∧ c ∉ used placed} :=
  let d := firstIndex (fun d => start - d ∈ s ∧ start - d ∉ used placed) (by
    obtain ⟨d, hd⟩ := existsFree s placed h start
    exact ⟨d, Finset.mem_sdiff.mp hd⟩)
  ⟨start - d.val, d.property⟩

/-- All positions strictly before the found column fail the search predicate. -/
theorem nextColumn_min (s : Finset (Fin n)) (placed : Fin k ↪ Fin n) (h : k < s.card)
    (start d : Fin n) (hd : d < start - (nextColumn s placed h start).val) :
    ¬ (start - d ∈ s ∧ start - d ∉ used placed) := by
  let _ := start.neZero
  simp only [nextColumn, sub_sub_cancel, firstIndex_val] at hd
  exact Fin.find_min _ hd

/-- Place the first `k` labels in order, searching from `start i` for the next label `i + 1`. -/
def place (s : Finset (Fin n)) (start : ℕ → Fin n) :
    (k : ℕ) → k ≤ s.card → Fin k ↪ Fin n
  | 0, _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | k + 1, h =>
    let placed := place s start k (by omega)
    let c := nextColumn s placed (by omega) (start k)
    appendColumn placed c.val c.property.2
termination_by structural k _ => k

/-- The chosen positions always belong to the row of balls. -/
theorem place_mem (s : Finset (Fin n)) (start : ℕ → Fin n) (h : k ≤ s.card) (i : Fin k) :
    place s start k h i ∈ s := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [place]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [appendColumn, Function.Embedding.coeFn_mk, Fin.snoc_last] using
        (nextColumn s (place s start k (by omega)) (by omega) (start k)).property.1
    · simpa only [appendColumn, Function.Embedding.coeFn_mk, Fin.snoc_castSucc] using
        ih (by omega) j

/-- Label positions in paper row `r`. Row zero is an auxiliary empty row. -/
def labelled (Q : MultilineQueue n) : (r : ℕ) → r ≤ n - 1 → Fin r ↪ Fin n
  | 0, _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | r + 1, hr =>
    let row : Fin (n - 1) := ⟨r, by omega⟩
    let above := Q.labelled r (by omega)
    -- The fresh label takes the last unlabelled ball, regardless of its starting column.
    place (Q.balls row) (fun i => if hi : i < r then above ⟨i, hi⟩ else ⟨0, by omega⟩)
      (r + 1) (Nat.le_of_eq (Q row).property.symm)
termination_by structural r _ => r

/-- The computed positions in each actual row are exactly its original balls. -/
theorem used_labelled (Q : MultilineQueue n) (r : Fin (n - 1)) :
    used (Q.labelled (r.val + 1) (by omega)) = Q.balls r := by
  refine Finset.eq_of_subset_of_card_le (fun _ hc => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hc
    rw [labelled]
    exact place_mem _ _ _ i
  · simpa only [balls, used, Finset.card_map, Finset.card_univ, Fintype.card_fin] using
      Nat.le_of_eq (Q r).property

/-- The label in an actual row and column (zero-based), or `none` at a vacancy. -/
def ballLabel (Q : MultilineQueue n) (r : Fin (n - 1)) (c : Fin n) : Option (Fin (r.val + 1)) :=
  Fin.find? fun i => decide (Q.labelled (r.val + 1) (by omega) i = c)

/-- The bottom row's label positions, with the last label placed at the unique vacancy. -/
def completedBottom (Q : MultilineQueue (n + 1)) : Fin (n + 1) ↪ Fin (n + 1) :=
  let placed := Q.labelled n (by omega)
  let c := nextColumn Finset.univ placed (by simp) 0
  appendColumn placed c.val c.property.2

/-- The position of the extra label is a vacancy in the actual bottom row. -/
theorem completedBottom_last_notMem (Q : MultilineQueue (n + 1)) (h : 0 < n) :
    Q.completedBottom (Fin.last n) ∉ Q.balls ⟨n - 1, by omega⟩ := by
  cases n with
  | zero => omega
  | succ n =>
    change Q.completedBottom (Fin.last (n + 1)) ∉ Q.balls (Fin.last n)
    rw [← used_labelled Q (Fin.last n)]
    simpa only [completedBottom, appendColumn, Function.Embedding.coeFn_mk, Fin.snoc_last,
      Fin.val_last] using
      (nextColumn Finset.univ (Q.labelled (n + 1) (by omega)) (by simp) 0).property.2

/-- The label at a column in the completed bottom row. -/
def bottomLabel (Q : MultilineQueue (n + 1)) (c : Fin (n + 1)) :
    {i // Q.completedBottom i = c} :=
  firstIndex (fun i => Q.completedBottom i = c)
    (Q.completedBottom.injective.bijective_of_finite.surjective c)

/-- The type read from right to left, with the unique bottom vacancy read as the largest label. -/
def queueType (Q : MultilineQueue (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun c := (Q.bottomLabel c).val
  invFun := Q.completedBottom
  left_inv c := (Q.bottomLabel c).property
  right_inv i := Q.completedBottom.injective (Q.bottomLabel (Q.completedBottom i)).property

/-- A computable enumeration of ball placements in a row of the given size. -/
def rowChoices (n r : ℕ) : Finset (Set.powersetCard (Fin n) r) :=
  let s := (Finset.univ : Finset (Fin n)).powersetCard r
  s.attach.map
    ⟨fun (a : ↥s) => ⟨a.val, (Finset.mem_powersetCard.mp a.property).2⟩,
      fun _ _ h => Subtype.ext (congrArg (fun b : Set.powersetCard (Fin n) r => b.val) h)⟩

/-- Every row placement of the given size occurs in the enumeration. -/
@[simp] theorem mem_rowChoices (s : Set.powersetCard (Fin n) k) : s ∈ rowChoices n k := by
  rw [rowChoices, Finset.mem_map]
  refine ⟨⟨s.val, ?_⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property⟩

/-- Enumerate every multiline queue by independently choosing the balls of each row. -/
def allQueues (n : ℕ) : Finset (MultilineQueue n) :=
  Fintype.piFinset fun r => rowChoices n (r.val + 1)

/-- Every multiline queue occurs in the enumeration. -/
@[simp] theorem mem_allQueues (Q : MultilineQueue n) : Q ∈ allQueues n :=
  Fintype.mem_piFinset.mpr fun r => mem_rowChoices (Q r)

/-- The finite set of multiline queues of type `w`, tested by comparing label positions. -/
def ofType (w : Equiv.Perm (Fin (n + 1))) : Finset (MultilineQueue (n + 1)) :=
  (allQueues (n + 1)).filter fun Q =>
    -- Check the vacancy prescribed by `w` before running the labelling algorithm.
    (if h : 0 < n then w.symm (Fin.last n) ∉ Q.balls ⟨n - 1, by omega⟩ else True) ∧
      ∀ i, Q.completedBottom i = w.symm i

/-- Membership in `ofType` is exactly equality of the queue's type with `w`. -/
@[simp] theorem mem_ofType {w : Equiv.Perm (Fin (n + 1))} {Q : MultilineQueue (n + 1)} :
    Q ∈ ofType w ↔ Q.queueType = w := by
  simp only [ofType, Finset.mem_filter, mem_allQueues, true_and]
  refine ⟨fun h => Equiv.symm_bijective.injective (Equiv.ext h.2), ?_⟩
  rintro rfl
  refine ⟨?_, fun _ => rfl⟩
  split
  · exact Q.completedBottom_last_notMem ‹0 < n›
  · trivial

/-- A site is a pair of a row and column, each indexed from zero. -/
abbrev Site (n : ℕ) := Fin (n - 1) × Fin n

/-- The sites not occupied by a ball. -/
def vacancies (Q : MultilineQueue n) : Finset (Site n) :=
  Finset.univ.filter fun b => b.2 ∉ Q.balls b.1

/-- Whether a search from the previous row passes through this site before it stops.
The tested offsets are zero up to, but not including, the destination's offset. -/
def searchTraverses (Q : MultilineQueue n) (b : Site n) (i : Fin b.1.val) : Bool :=
  let above := Q.labelled b.1.val (by have := b.1.isLt; omega)
  let here := Q.labelled (b.1.val + 1) (by have := b.1.isLt; omega)
  decide (above i - b.2 < above i - here i.castSucc)

/-- The one-based factor index `i(b)` at a vacancy: the first label to traverse it,
or its row number if no search visits it. -/
def vacancyIndex (Q : MultilineQueue n) (b : Site n) : ℕ :=
  match Fin.find? (Q.searchTraverses b) with
  | some i => i.val + 1
  | none => b.1.val + 1

/-- The unmarked queue weight. Each vacancy in row `r` contributes all of `x₁, …, xᵣ`
except `xᵢ₍ᵦ₎`. -/
def weight {M : Type*} [CommMonoid M] (Q : MultilineQueue n) (x : ℕ → M) : M :=
  ∏ b ∈ Q.vacancies, ∏ p ∈ (Finset.range (b.1.val + 1)).filter
    (fun p => p + 1 ≠ Q.vacancyIndex b), x (p + 1)

/-- A marking of a queue is a subset of its vacancies. -/
abbrev Marks (Q : MultilineQueue n) := {m : Finset (Site n) // m ⊆ Q.vacancies}

/-- The factor added by marking the indicated vacancies. -/
def markFactor {M : Type*} [CommMonoid M] {Q : MultilineQueue n} (m : Q.Marks)
    (x t : ℕ → M) : M :=
  ∏ b ∈ m.val, t (b.2.val + 1) * x (Q.vacancyIndex b)

/-- The queue's contribution to the marked generating function, summing over all markings
by multiplying `1 + t_c x_i` over the vacancies. -/
def generatingWeight {R : Type*} [CommSemiring R] (Q : MultilineQueue n) (x t : ℕ → R) : R :=
  Q.weight x * ∏ b ∈ Q.vacancies, (1 + t (b.2.val + 1) * x (Q.vacancyIndex b))

/-- Expanding the generating weight gives exactly the weights of all marked versions
of the queue. -/
theorem generatingWeight_eq_sum {R : Type*} [CommSemiring R] (Q : MultilineQueue n)
    (x t : ℕ → R) :
    Q.generatingWeight x t = ∑ m ∈ Q.vacancies.powerset.attach,
      Q.weight x * markFactor ⟨m.val, Finset.mem_powerset.mp m.property⟩ x t := by
  rw [generatingWeight, Finset.prod_one_add, Finset.mul_sum]
  exact (Finset.sum_attach _ (fun m =>
    Q.weight x * ∏ b ∈ m, t (b.2.val + 1) * x (Q.vacancyIndex b))).symm

/-- The queue sum on the right-hand side of the paper's marked-queue formula. -/
def generatingFunction {R : Type*} [CommSemiring R] (w : Equiv.Perm (Fin (n + 1)))
    (x t : ℕ → R) : R :=
  ∑ Q ∈ ofType w, Q.generatingWeight x t

/-- The vacancies in the specified columns, where `columns` uses zero-based indices. -/
def vacanciesIn (Q : MultilineQueue n) (columns : Finset (Fin n)) : Finset (Site n) :=
  Q.vacancies.filter fun b => b.2 ∈ columns

/-- The number of ways to mark `j` vacancies in the specified columns of a queue of type `w`. -/
def countMarks (w : Equiv.Perm (Fin (n + 1))) (columns : Finset (Fin (n + 1))) (j : ℕ) : ℕ :=
  ∑ Q ∈ ofType w, ((Q.vacanciesIn columns).card).choose j

/-- The pairs of a queue of type `w` and exactly `j` marks in the given columns. -/
def markedQueues (w : Equiv.Perm (Fin (n + 1))) (columns : Finset (Fin (n + 1))) (j : ℕ) :
    Finset (Σ _ : MultilineQueue (n + 1), Finset (Site (n + 1))) :=
  (ofType w).sigma fun Q => (Q.vacanciesIn columns).powersetCard j

/-- Summing the binomial counts indeed counts distinct marked queues. -/
theorem card_markedQueues (w : Equiv.Perm (Fin (n + 1))) (columns : Finset (Fin (n + 1)))
    (j : ℕ) : (markedQueues w columns j).card = countMarks w columns j := by
  simp only [markedQueues, Finset.card_sigma, Finset.card_powersetCard, countMarks]

end MultilineQueue

end TasepSchubert
