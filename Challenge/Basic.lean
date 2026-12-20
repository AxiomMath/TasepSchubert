/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Fin.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.KrullDimension
public import Mathlib.Order.Monotone.Defs
public import Mathlib.Order.Preorder.Finite
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.Topology.Sober

/-! # The formal challenge

This file states the 9 numbered results of the paper, with the definitions they use.
-/

/-! ## Jump rates and steady states -/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace TasepSchubert

/-- Integer polynomials in the two alphabets of jump parameters. -/
abbrev WeightPoly := MvPolynomial (ℕ ⊕ ℕ) ℤ

/-- The first-alphabet variable `x_p`, with its literal subscript. -/
def xVar (p : ℕ) : WeightPoly := MvPolynomial.X (Sum.inl p)

/-- The second-alphabet variable `u_k`, with its literal subscript. -/
def uVar (k : ℕ) : WeightPoly := MvPolynomial.X (Sum.inr k)

/-- The linear form `x_p + u_k`; it is a jump rate on `n` sites when
`p, k ≥ 1` and `p + k ≤ n`. -/
def jumpRate (p k : ℕ) : WeightPoly := xVar p + uVar k

/-- The parameter `v_h = u_{n+1-h}` for jumping over the particle of label `h`. -/
def vVar (n h : ℕ) : WeightPoly := uVar (n + 1 - h)

/-- The rate for a particle of label `p` to jump over a particle of label `h`, for
one-based labels `1 ≤ p < h ≤ n`. -/
def particleRate (n p h : ℕ) : WeightPoly := jumpRate p (n + 1 - h)

/-- The next site clockwise, wrapping the last site to the first. -/
def nextSite {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The state obtained by swapping the entries at `i` and its clockwise successor. -/
def swapAdjacent {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : Equiv.Perm (Fin n) :=
  (Equiv.swap i (nextSite i)).trans w

/-- The rate of leaving `w` through the bond starting at `i`, zero if the swap is forbidden. -/
def outgoingRate {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : WeightPoly :=
  if w i < w (nextSite i) then
    particleRate n ((w i).val + 1) ((w (nextSite i)).val + 1)
  else 0

/-- The rate of entering `w` through the bond starting at `i`, from the swapped state. -/
def incomingRate {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : WeightPoly :=
  outgoingRate (swapAdjacent w i) i

/-- The prescribed weight of the identity word, `∏_{1 ≤ p < h ≤ n} (x_p + v_h)^(h-p-1)`. -/
def identityWeight (n : ℕ) : WeightPoly :=
  ∏ h ∈ Finset.Icc 1 n, ∏ p ∈ Finset.Icc 1 (h - 1), particleRate n p h ^ (h - p - 1)

/-- A weight family is normalized at the identity and balances the outgoing and incoming
weight flux at each state. The sum is over clockwise bonds. -/
def IsSteadyState {n : ℕ} (ψ : Equiv.Perm (Fin n) → WeightPoly) : Prop :=
  ψ (Equiv.refl (Fin n)) = identityWeight n ∧
    ∀ w, (∑ i : Fin n, outgoingRate w i) * ψ w =
      ∑ i : Fin n, incomingRate w i * ψ (swapAdjacent w i)

/-- Site `b` is strictly between sites `a` and `c` on the clockwise arc from `a` to `c`.
The three disjuncts allow the arc to cross the end of the one-line word. -/
abbrev cyclicBetween {n : ℕ} (a b c : Fin n) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

/-- The set `C_r(w)` of one-based particle labels greater than `r + 1` encountered
clockwise after `r + 1` and before `r`. It is empty when either endpoint is not a label. -/
def cSet {n : ℕ} (w : Equiv.Perm (Fin n)) (r : ℕ) : Finset ℕ :=
  if hr : 0 < r ∧ r < n then
    let a := w.symm ⟨r, hr.2⟩
    let c := w.symm ⟨r - 1, Nat.lt_of_le_of_lt (Nat.sub_le r 1) hr.2⟩
    (Finset.univ.filter fun h : Fin n => r < h.val ∧ cyclicBetween a (w.symm h) c).map
      ⟨fun h => h.val + 1, fun _ _ hh => Fin.ext (Nat.add_right_cancel hh)⟩
  else ∅

/-- The multiplicity of `x_p + u_k` in the canonical rate product. For a jump rate,
this counts the `r` with `p ≤ r ≤ n - 2` for which `n + 1 - k` belongs to `C_r(w)`. -/
def etaExponent {n : ℕ} (w : Equiv.Perm (Fin n)) (p k : ℕ) : ℕ :=
  if 0 < p ∧ 0 < k ∧ p + k ≤ n then
    ((Finset.Icc p (n - 2)).filter fun r => n + 1 - k ∈ cSet w r).card
  else 0

/-- The canonical product `η_w`, with one factor `x_p + v_h` for each
`1 ≤ r ≤ n - 2`, `h ∈ C_r(w)`, and `1 ≤ p ≤ r`. -/
def eta {n : ℕ} (w : Equiv.Perm (Fin n)) : WeightPoly :=
  ∏ r ∈ Finset.Icc 1 (n - 2), ∏ h ∈ cSet w r, ∏ p ∈ Finset.Icc 1 r, particleRate n p h

/-- Specialization at `u = 0`, retaining first-alphabet polynomials in `WeightPoly`. -/
def specializeUZero : WeightPoly →+* WeightPoly :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Sum.elim xVar (fun _ => 0))

end TasepSchubert

end

end

/-! ## Site polynomials -/

@[expose] public section

namespace TasepSchubert

open MvPolynomial

/-- A polynomial in the site variables with two alphabets of coefficients. -/
abbrev SitePoly (n : ℕ) := MvPolynomial (Fin n) WeightPoly

/-- The site factors in the initial condition, without the normalization of the stationary weight.
The first product is over particles before this site, the second over particles after it. -/
noncomputable def initialSiteFactors (n : ℕ) : SitePoly n :=
  ∏ c : Fin n,
    (∏ p ∈ Finset.range c.val,
      (1 + C (X (Sum.inl (p + 1)) : WeightPoly) * X c)) *
    ∏ k ∈ Finset.range (n - 1 - c.val),
      (1 - C (X (Sum.inr (k + 1)) : WeightPoly) * X c)

/-- Cantini's system for the normalized deformed family `G`, in the `t` coordinates of
Section 3. The permutation is a map from sites to labels; right rotation sends the old last
entry to the new first site. The bound on exponents applies separately at every site. -/
structure IsSpectralFamily {n : ℕ} (ψ : Equiv.Perm (Fin n) → WeightPoly)
    (G : Equiv.Perm (Fin n) → SitePoly n) : Prop where
  /-- The constant site coefficient is the ordinary stationary weight. -/
  constant : ∀ w, (G w).coeff 0 = ψ w
  /-- Each site exponent is at most `n - 1`. -/
  degree_bound : ∀ w, ∀ a ∈ (G w).support, ∀ c, a c ≤ n - 1
  /-- Initial condition for the identity word. -/
  base : G (Equiv.refl _) = C (ψ (Equiv.refl _)) * initialSiteFactors n
  /-- Cyclic rotation of the word with the corresponding permutation of the site variables. -/
  rotate : ∀ w, G ((finRotate n).symm.trans w) = rename (finRotate n) (G w)
  /-- Adjacent exchange at a descent, with the denominators cleared. -/
  exchange : ∀ (w : Equiv.Perm (Fin n)) (i j : Fin n), j.val = i.val + 1 → w j < w i →
    let x : SitePoly n := C (X (Sum.inl ((w j).val + 1)) : WeightPoly)
    let v : SitePoly n := C (X (Sum.inr (n - (w i).val)) : WeightPoly)
    (x + v) * (X i - X j) * G ((Equiv.swap i j).trans w) =
      (1 - v * X i) * (1 + x * X j) * (G w - rename (Equiv.swap i j) (G w))

end TasepSchubert

end

/-! ## Schubert polynomials -/

@[expose] public section

open scoped BigOperators

open MvPolynomial

namespace TasepSchubert

/-- The polynomial geometric sum for the divided difference of a power. -/
def powerDifference {R : Type*} [CommSemiring R] (x y : R) (m : ℕ) : R :=
  ∑ t ∈ Finset.range m, x ^ t * y ^ (m - 1 - t)

/-- The monomial divided difference, obtained by subtracting the two power differences. -/
noncomputable def dividedDifferenceMonomial {ι : Type*} [DecidableEq ι]
    {R : Type*} [CommRing R] (a b : ι) (d : ι →₀ ℕ) (c : R) : MvPolynomial ι R :=
  monomial ((d.erase a).erase b) c *
    (powerDifference (X a) (X b) (d a) * X b ^ d b -
      X b ^ d a * powerDifference (X a) (X b) (d b))

/-- The divided difference in variables `a` and `b`, computed term by term without division. -/
noncomputable def dividedDifference {ι : Type*} [DecidableEq ι]
    {R : Type*} [CommRing R] (a b : ι) (f : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ d ∈ f.support, dividedDifferenceMonomial a b d (f.coeff d)

/-- The paper's `∂ᵢˣ`, using the literal subscript `i` of the left variable. -/
noncomputable def dividedDifferenceX (i : ℕ) (f : WeightPoly) : WeightPoly :=
  dividedDifference (Sum.inl i) (Sum.inl (i + 1)) f

/-- The positive subscript pairs `(p, k)` satisfying `p + k ≤ n`. -/
def schubertRatePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun (p, k) => 0 < p ∧ 0 < k ∧ p + k ≤ n

/-- The staircase product for the longest permutation of size `N`, at `(x; -u)`. -/
noncomputable def doubleSchubertLongest (N : ℕ) : WeightPoly :=
  ∏ pk ∈ schubertRatePairs N, jumpRate pk.1 pk.2

/-- A natural-valued measure that decreases when an adjacent ascent is interchanged. -/
def ascentMeasure {N : ℕ} (σ : Equiv.Perm (Fin N)) : ℕ :=
  ∑ j : Fin N, j.val * (σ j).val

/-- Compute by walking to the longest permutation via the first adjacent ascent at each step. -/
noncomputable def doubleSchubertSucc {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    WeightPoly :=
  if h : σ = Fin.revPerm then doubleSchubertLongest (n + 1)
  else
    -- A permutation other than the reverse permutation has an adjacent ascent.
    have hasc : ∃ i : Fin n, σ i.castSucc < σ i.succ := by
      by_contra hno
      apply h
      have hAnti : StrictAnti σ := Fin.strictAnti_iff_succ_lt.mpr fun i =>
        lt_of_le_of_ne (le_of_not_gt (fun hi => hno ⟨i, hi⟩))
          (fun he => (ne_of_gt (Fin.castSucc_lt_succ_iff.mpr le_rfl)) (σ.injective he))
      have hMono : StrictMono (fun i => (σ i).rev) := fun _ _ hij => Fin.rev_strictAnti (hAnti hij)
      apply Equiv.ext
      intro i
      simpa using congrArg Fin.rev (hMono.apply_eq (x := i))
    let i := Fin.find (fun i : Fin n => σ i.castSucc < σ i.succ) hasc
    dividedDifferenceX (i.val + 1) (doubleSchubertSucc (σ * Equiv.swap i.castSucc i.succ))
termination_by ascentMeasure σ
decreasing_by
  -- Interchanging an adjacent ascent decreases the measure by the gap between its values.
  have key : ∀ i : Fin n, σ i.castSucc < σ i.succ →
      ascentMeasure (σ * Equiv.swap i.castSucc i.succ) < ascentMeasure σ := by
    intro i hi
    let a := i.castSucc
    let b := i.succ
    have hab : a ≠ b := ne_of_lt (Fin.castSucc_lt_succ_iff.mpr le_rfl)
    let s := (Finset.univ : Finset (Fin (n + 1))).erase a
    have ha : a ∈ (Finset.univ : Finset (Fin (n + 1))) := Finset.mem_univ a
    have hb : b ∈ s := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    unfold ascentMeasure
    rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ _ hb,
      ← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add _ _ hb]
    have hs : (∑ j ∈ s.erase b, j.val * ((σ * Equiv.swap a b) j).val) =
        ∑ j ∈ s.erase b, j.val * (σ j).val := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_erase.mp hj
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hj'.2).1 hj'.1]
    rw [hs]
    simp only [a, b, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Fin.val_succ, Fin.val_castSucc, Nat.add_mul, one_mul]
    omega
  exact key _ (Fin.find_spec hasc)

/-- The double Schubert polynomial `𝔖_σ(x; -u)` of §2.2.
The recursion follows adjacent ascents to the reverse permutation; on the way back it applies
one divided difference for each adjacent descent, starting from the staircase product. -/
noncomputable def doubleSchubert {N : ℕ} (σ : Equiv.Perm (Fin N)) : WeightPoly :=
  match N with
  | 0 => doubleSchubertLongest 0
  | _ + 1 => doubleSchubertSucc σ

/-- The ordinary Schubert polynomial `𝔖_σ(x)`, obtained by setting all `u` variables to zero. -/
noncomputable def schubertX {N : ℕ} (σ : Equiv.Perm (Fin N)) : WeightPoly :=
  specializeUZero (doubleSchubert σ)

/-- The ordinary Schubert polynomial `𝔖_σ(u)`, using the same permutation as in `𝔖_σ(x)`. -/
noncomputable def schubertU {N : ℕ} (σ : Equiv.Perm (Fin N)) : WeightPoly :=
  rename Sum.swap (schubertX σ)

/-- A finite expansion with natural-number coefficients exists for every sufficiently large size.
The term index type can depend on the size and need not itself be finite. -/
def StableNonnegativeExpansion {A : Type*} [AddCommMonoid A] (Index : ℕ → Type*)
    (term : ∀ N, Index N → A) (f : A) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ (m : ℕ) (terms : Fin m → Index N) (c : Fin m → ℕ),
    f = ∑ j, c j • term N (terms j)

/-- Schubert positivity in the `x` alphabet (§2.2, Corollary 2.2, and Theorem 2.5). -/
def SchubertPositive (f : WeightPoly) : Prop :=
  StableNonnegativeExpansion (fun N => Equiv.Perm (Fin N)) (fun _ => schubertX) f

/-- All variables used have subscripts in `[n-1]`, in either alphabet. -/
def UsesSchubertVariables (n : ℕ) (f : WeightPoly) : Prop :=
  ∀ v ∈ f.vars, 0 < v.elim id id ∧ v.elim id id < n

/-- Stable positivity in products `𝔖_σ(x) 𝔖_τ(u)` using only the displayed variables
of size `n`, as in Theorem 2.1. -/
def SchubertProductPositive (n : ℕ) (f : WeightPoly) : Prop :=
  StableNonnegativeExpansion
    (fun N => {στ : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) //
      UsesSchubertVariables n (schubertX στ.1) ∧ UsesSchubertVariables n (schubertU στ.2)})
    (fun _ στ => schubertX στ.val.1 * schubertU στ.val.2) f

end TasepSchubert

end

/-! ## Moves -/

@[expose] public section

namespace TasepSchubert

/-- The position permutation that reads the old word in the order of the new word after a move
of type `r`. The first `r` positions are fixed, and the suffix is read starting at the old last
position. When the suffix is empty, this is the identity. -/
def movePositions (n r : ℕ) : Equiv.Perm (Fin n) :=
  let source (i : ℕ) := if i < r then i else if i = r then n - 1 else i - 1
  let target (i : ℕ) := if i < r then i else if i + 1 = n then r else i + 1
  { toFun := fun i => ⟨source i.val, by
      have := i.isLt
      dsimp only [source]
      repeat' first | omega | split⟩
    invFun := fun i => ⟨target i.val, by
      have := i.isLt
      dsimp only [target]
      repeat' first | omega | split⟩
    left_inv := fun i => by
      have := i.isLt
      apply Fin.ext
      change target (source i.val) = i.val
      dsimp only [source, target]
      repeat' first | omega | split
    right_inv := fun i => by
      have := i.isLt
      apply Fin.ext
      change source (target i.val) = i.val
      dsimp only [source, target]
      repeat' first | omega | split }

/-- A type-`r` move rotates the last `n - r` entries of `w` one position to the right. -/
def move {n : ℕ} (r : ℕ) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (movePositions n r).trans w

/-- A recorded move: its one-based type `r` and its moved entry `h`, as a zero-based label. -/
structure Move (n : ℕ) where
  /-- The paper's move type. -/
  r : ℕ
  /-- The label moved from the last position. -/
  h : Fin n
  deriving DecidableEq, Repr

/-- The canonical number `m_r` of moves of type `r`, recovered as `n - 1 - r - |C_r(w)|`
for `1 ≤ r ≤ n - 2`. Types outside this range have count zero. -/
def moveCount {n : ℕ} (w : Equiv.Perm (Fin n)) (r : ℕ) : ℕ :=
  if r = 0 then 0 else n - 1 - r - (cSet w r).card

/-- The types in the canonical encoding of a word beginning with `1`, in execution order. -/
def canonicalMoveTypes {n : ℕ} (w : Equiv.Perm (Fin n)) : List ℕ :=
  (List.range (n - 2)).reverse.flatMap fun k => List.replicate (moveCount w (k + 1)) (k + 1)

/-- Record each type and the actual last entry of the current word, before executing the move.
There are no entries to record when `n = 0`. -/
def recordMoves {n : ℕ} (w : Equiv.Perm (Fin n)) : List ℕ → List (Move n)
  | [] => []
  | r :: rs =>
    if hn : 0 < n then
      ⟨r, w ⟨n - 1, by omega⟩⟩ :: recordMoves (move r w) rs
    else []

/-- The canonical list of type/entry pairs for a permutation beginning with `1`. Recover the
counts from the cyclic order of `w`, then execute those moves from the identity to read off the
entries. The output depends only on the cyclic order of the input. -/
def canonicalMoves {n : ℕ} (w : Equiv.Perm (Fin n)) : List (Move n) :=
  recordMoves (Equiv.refl _) (canonicalMoveTypes w)

/-- Extraction parameters for `m` columns and `n` sites. They can be specified independently
of any word or move sequence, as in Section 4 of the paper. -/
structure ExtractionData (n m : ℕ) where
  /-- The sequence of widths `b_j`, indexed by zero-based move indices. -/
  b : Fin m → ℕ

namespace ExtractionData

variable {n m : ℕ}

/-- The width sequence is weakly increasing and takes values below `n - 1`, as in Section 4. -/
def Valid (a : ExtractionData n m) : Prop :=
  Monotone a.b ∧ ∀ j, a.b j < n - 1

/-- Build the extraction parameters from a sequence of one-based move types. The widths recover
those types via `r` when all the types are at most `n - 1`. -/
def ofTypes (n : ℕ) (r : Fin m → ℕ) : ExtractionData n m :=
  ⟨fun j => n - 1 - r j⟩

/-- The one-based move type corresponding to a width `b_j`. -/
def r (a : ExtractionData n m) (j : Fin m) : ℕ :=
  n - 1 - a.b j

/-- The earlier indices `i` whose contribution extends to column `j`. -/
def I (a : ExtractionData n m) (j : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun i => i < j ∧ j.val ≤ i.val + a.b i

/-- The number `d_j` of earlier contributions to column `j`. -/
def d (a : ExtractionData n m) (j : Fin m) : ℕ :=
  (a.I j).card

/-- The number `lambda_j` of earlier indices excluded from `I_j`. -/
def lambda (a : ExtractionData n m) (j : Fin m) : ℕ :=
  j.val - a.d j

/-- The final spectral length `L_j`: the initial length `r_j + 1` grows by one at each later
move, up to the number of sites. -/
def L (a : ExtractionData n m) (j : Fin m) : ℕ :=
  min n (a.r j + 1 + (m - (j.val + 1)))

/-- The number `q_c` of lengths reaching site `c` (paper site `c.val + 1`). -/
def q (a : ExtractionData n m) (c : Fin n) : ℕ :=
  (Finset.univ.filter fun j => c.val + 1 ≤ a.L j).card

/-- The spectral cutoff `p_c = c - 1 - m + q_c` in paper indices. Add `q_c` before subtracting
`m` so the subtraction is truncated only on the result, not on an intermediate expression. -/
def p (a : ExtractionData n m) (c : Fin n) : ℕ :=
  c.val + a.q c - m

end ExtractionData

end TasepSchubert

end

/-! ## Residues -/

@[expose] public section

open scoped BigOperators

namespace TasepSchubert

noncomputable section

/-- Polynomials in the auxiliary move variables. -/
abbrev MovePolynomial (m : ℕ) := MvPolynomial (Fin m) WeightPoly

/-- Formal power series in the site variables. -/
abbrev SiteSeries (n : ℕ) := MvPowerSeries (Fin n) WeightPoly

/-- The width function of the extraction data obtained from the move types. -/
abbrev residueBounds {m : ℕ} (n : ℕ) (r : Fin m → ℕ) : Fin m → ℕ :=
  (ExtractionData.ofTypes n r).b

/-- The product `D` of the factors `ζ_j - ζ_i` over `i ∈ I_j`. The sets `I_j` use only the
widths `b`, so the site count of the extraction data may be taken to be zero. -/
def D {m : ℕ} (b : Fin m → ℕ) : MovePolynomial m :=
  let a : ExtractionData 0 m := ⟨b⟩
  ∏ j, ∏ i ∈ a.I j, (MvPolynomial.X j - MvPolynomial.X i)

/-- The product `B` of `x_p + ζ_j` for `1 ≤ p ≤ n - 1 - d_j` at each move `j`. -/
def B {m : ℕ} (n : ℕ) (b : Fin m → ℕ) : MovePolynomial m :=
  let a : ExtractionData n m := ⟨b⟩
  ∏ j, ∏ p ∈ Finset.range (n - 1 - a.d j),
    (MvPolynomial.C (xVar (p + 1)) + MvPolynomial.X j)

/-- The residue of `z ^ d` with cutoff `b` and denominator `∏ k, (z - a k)`.
It is zero below the cutoff, and otherwise the complete homogeneous function of degree `d - b`
in the roots `a`, with no alternating sign. This is the coefficient of `z⁻¹` at infinity. -/
def residuePower {A : Type*} [CommSemiring A] (b : ℕ) (a : Fin (b + 1) → A) (d : ℕ) : A :=
  if b ≤ d then MvPolynomial.eval a (MvPolynomial.hsymm (Fin (b + 1)) A (d - b)) else 0

/-- Univariate residue over a coefficient semiring, extended linearly from powers of `z`. -/
def residueUnivariate {A : Type*} [CommSemiring A] (b : ℕ) (a : Fin (b + 1) → A) :
    Polynomial A →ₗ[A] A :=
  (Polynomial.basisMonomials A).constr A (residuePower b a)

/-- The simultaneous residue `ℛ_𝐫`. The power of each move variable `ζ_j` is tested
against `b j`, with roots `u_1, …, u_(b j + 1)`. -/
def residue {m : ℕ} (b : Fin m → ℕ) : MovePolynomial m →ₗ[WeightPoly] WeightPoly :=
  (MvPolynomial.basisMonomials (Fin m) WeightPoly).constr WeightPoly fun d =>
    ∏ j, residuePower (b j) (fun k => uVar (k.val + 1)) (d j)

/-- The right-hand side of Proposition 3.1 for the supplied move types. -/
def formulaRhs {m : ℕ} (n : ℕ) (r : Fin m → ℕ) : WeightPoly :=
  let b := (ExtractionData.ofTypes n r).b
  residue b (D b * B n b)

/-- The series `H_L(z) = ∏_{c ≤ L} (1 - t_c z)⁻¹` in the site variables.
A monomial supported in the first `L` sites has coefficient `z` raised to its total degree;
all other coefficients are zero. -/
def H {A : Type*} [CommSemiring A] {n : ℕ} (L : ℕ) (z : A) : MvPowerSeries (Fin n) A :=
  fun d =>
    if d.support ⊆ Finset.univ.filter (fun c : Fin n => c.val < L) then
      z ^ d.sum (fun _ e => e)
    else 0

/-- The simultaneous residue extended coefficientwise to formal series. -/
def residueSeries {m n : ℕ} (b : Fin m → ℕ) (F : MvPowerSeries (Fin n) (MovePolynomial m)) :
    SiteSeries n :=
  fun d => residue b (MvPowerSeries.coeff d F)

/-- The univariate site factor `P_a(t) = ∏_{p=1}^a (1 + x_p t)`. -/
def P (a : ℕ) : Polynomial WeightPoly :=
  ∏ p ∈ Finset.range a, (1 + Polynomial.C (xVar (p + 1)) * Polynomial.X)

/-- The univariate site factor `Q_h(t) = 1 - v_h t` for literal label `h`. -/
def Q (n h : ℕ) : Polynomial WeightPoly := 1 - Polynomial.C (vVar n h) * Polynomial.X

/-- The product `Q_w(t)` over the supplied moved entries, with repetitions. -/
def Qw {m n : ℕ} (h : Fin m → Fin n) : Polynomial WeightPoly := ∏ j, Q n ((h j).val + 1)

/-- The product `Q_{w,c}(t)` of `Q_w(t)` and `Q_{w_i}(t)` for sites `i > c`. -/
def Qwc {m n : ℕ} (w : Fin n → Fin n) (h : Fin m → Fin n) (c : Fin n) :
    Polynomial WeightPoly :=
  Qw h * ∏ i ∈ Finset.univ.filter (fun i => c < i), Q n ((w i).val + 1)

/-- Substitution of the site variable `t_c` into a univariate polynomial over `WeightPoly`. -/
def atSite {n : ℕ} (c : Fin n) : Polynomial WeightPoly →+* SitePoly n :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X c)

/-- The product of the factors `P_{p_c}(t_c) Q_{w,c}(t_c)` outside the residue. -/
def siteFactors {m n : ℕ} (w : Fin n → Fin n) (r : Fin m → ℕ) (h : Fin m → Fin n) :
    SitePoly n :=
  ∏ c, atSite c (P ((ExtractionData.ofTypes n r).p c) * Qwc w h c)

/-- The formal series `DB ∏_j H_{L_j}(ζ_j)` before coefficient extraction. -/
def spectralIntegrand {m : ℕ} (n : ℕ) (r : Fin m → ℕ) :
    MvPowerSeries (Fin n) (MovePolynomial m) :=
  let a := ExtractionData.ofTypes n r
  MvPowerSeries.C (D a.b * B n a.b) * ∏ j, H (a.L j) (MvPolynomial.X j)

/-- The full right-hand side of Proposition 3.3 (the formula for `G_w / η_w`). -/
def spectralRhs {m n : ℕ} (w : Fin n → Fin n) (r : Fin m → ℕ) (h : Fin m → Fin n) :
    SiteSeries n :=
  (siteFactors w r h : SiteSeries n) *
    residueSeries (ExtractionData.ofTypes n r).b (spectralIntegrand n r)

/-- The right-hand side of Lemma 3.4 over a general commutative coefficient semiring.
The family `a` gives the roots `v_h` at literal labels `h`; the residue uses `v_n, …, v_(r+1)`.
For `f.natDegree ≤ n - 1`, `f.reflect (n - 1)` represents `z^(n-1) f(1/z)`.
The lemma uses `1 ≤ r ≤ n - 2`, so `H` involves exactly the first `r + 1` sites. -/
def ddRhs {A : Type*} [CommSemiring A] (n r : ℕ) (a : ℕ → A) (f : Polynomial A) :
    MvPowerSeries (Fin n) A :=
  let b := n - 1 - r
  let F : MvPowerSeries (Fin n) (Polynomial A) :=
    MvPowerSeries.C (f.reflect (n - 1)) * H (r + 1) Polynomial.X
  fun d => residueUnivariate b (fun k => a (n - k.val)) (MvPowerSeries.coeff d F)

end

end TasepSchubert

end

/-! ## Divided differences along a chain -/

@[expose] public section

namespace TasepSchubert

open MvPolynomial

/-- `Q_{>i}(t_c)`, with a generic choice of roots `a h`. -/
noncomputable def rootTail {A : Type*} [CommRing A] {n : ℕ} (a : ℕ → A) (i : ℕ)
    (c : Fin n) : MvPolynomial (Fin n) A :=
  ∏ h ∈ Finset.Ioc i n, (1 - C (a h) * X c)

/-- Apply the first `r` adjacent divided differences, starting with the leftmost bond. -/
noncomputable def chainDD {A : Type*} [CommRing A] {n : ℕ} (r : ℕ)
    (f : MvPolynomial (Fin n) A) : MvPolynomial (Fin n) A :=
  (List.range r).foldl (fun g i ↦ if hi : i + 1 < n then
    dividedDifference (⟨i, by omega⟩ : Fin n) ⟨i + 1, hi⟩ g else g) f

/-- Numerator before taking the divided differences of Lemma 3.4. -/
noncomputable def chainInput {A : Type*} [CommRing A] {n : ℕ} (r : Fin n) (a : ℕ → A)
    (f : Polynomial A) : MvPolynomial (Fin n) A :=
  f.eval₂ C (X (⟨0, Nat.zero_lt_of_lt r.isLt⟩ : Fin n)) *
    ∏ i : Fin r.val, rootTail a (i.val + 1) (⟨i.val + 1, by omega⟩ : Fin n)

/-- Denominator of the normalized iterated divided difference in Lemma 3.4. -/
noncomputable def chainDenominator {A : Type*} [CommRing A] {n : ℕ} (r : Fin n)
    (a : ℕ → A) : MvPolynomial (Fin n) A :=
  rootTail a r.val r * ∏ i : Fin r.val, rootTail a (i.val + 1) (⟨i.val, by omega⟩ : Fin n)

end TasepSchubert

end

/-! ## Chow groups and Chern classes -/

@[expose] public section

namespace TasepSchubert.Chow

open AlgebraicGeometry CategoryTheory

universe u

/-- A single generator of rational equivalence: the divisor of a nonzero rational function on
an integral closed subscheme, extended by zero to the ambient scheme. The coefficient condition
uses that a closed immersion is injective on points and preserves their residue fields. -/
def IsPrincipalCycle {X : Scheme.{u}} (D : AlgebraicCycle X ℤ) : Prop :=
  ∃ (Z : Scheme.{u}) (i : Z ⟶ X) (_ : IsClosedImmersion i) (_ : IsIntegral Z)
    (_ : IsLocallyNoetherian Z) (f : Z.functionField),
    f ≠ 0 ∧ (∀ z : Z, D (i z) = Z.ord f z) ∧
      ∀ x : X, x ∉ Set.range (fun z : Z => i z) → D x = 0

/-- The subgroup of cycles rationally equivalent to zero. -/
def rationalEquivalences (X : Scheme.{u}) : AddSubgroup (AlgebraicCycle X ℤ) :=
  AddSubgroup.closure {D | IsPrincipalCycle D}

/-- The integral additive Chow group of a Noetherian scheme, with all dimensions combined. -/
abbrev Group (X : Scheme.{u}) [IsNoetherian X] : Type u :=
  AlgebraicCycle X ℤ ⧸ rationalEquivalences X

/-- The class of a cycle modulo rational equivalence. -/
def cycleClass {X : Scheme.{u}} [IsNoetherian X] : AlgebraicCycle X ℤ →+ Group X :=
  QuotientAddGroup.mk' (rationalEquivalences X)

/-- The class of an integral closed subscheme, with coefficient one at its generic point. -/
noncomputable def subvarietyClass {Z X : Scheme.{u}} [IsIntegral Z] [IsNoetherian X]
    (i : Z ⟶ X) [IsClosedImmersion i] : Group X := by
  classical
  exact cycleClass (Function.locallyFinsuppWithin.single (i (genericPoint Z)) 1)

/-- An effective Chow class has a representative whose cycle coefficients are nonnegative. -/
def IsEffective {X : Scheme.{u}} [IsNoetherian X] (a : Group X) : Prop :=
  ∃ D : AlgebraicCycle X ℤ, (∀ x : X, 0 ≤ D x) ∧ cycleClass D = a

/-- A proper pushforward at the level of representatives over a field. An integral component
contributes zero if its image has smaller dimension, and otherwise contributes the residue
field degree times its image. Turning this relation into a homomorphism on Chow groups requires
descent through rational equivalence. -/
def IsProperPushforward {K : Type u} [Field K] {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (s : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType s] (f : X ⟶ Y) [IsProper f] (a : Group X) (b : Group Y) : Prop :=
  ∃ D : AlgebraicCycle X ℤ, cycleClass D = a ∧
    cycleClass (D.map f Order.height Order.height) = b

/-- An algebraic vector bundle is a finite locally free sheaf of modules. -/
def IsVectorBundle {X : Scheme.{u}} (F : SheafOfModules X.ringCatSheaf) : Prop :=
  F.IsLocallyFree ∧ F.IsFiniteType

/-- Global generation means that some family of global sections induces an epimorphism from
its free sheaf of modules onto the given sheaf. -/
def IsGloballyGenerated {X : Scheme.{u}} (F : SheafOfModules X.ringCatSheaf) : Prop :=
  Nonempty F.GeneratingSections

/-- A sheaf has rank `r` if some cover trivializes it with `r` generators on every member. -/
def HasRank {X : Scheme.{u}} (F : SheafOfModules X.ringCatSheaf) (r : ℕ) : Prop :=
  ∃ q : F.LocalGeneratorsData.{u}, q.IsLocallyFreeData ∧
    ∀ i : q.I, Nonempty ((q.generators i).I ≃ Fin r)

/-- A line subbundle is a rank-one subsheaf with locally free, finite type quotient. In
particular, the inclusion is locally split and remains injective upon pullback. -/
def IsLineSubbundle {X : Scheme.{u}} {L E : X.Modules} (i : L ⟶ E) : Prop :=
  Mono i ∧ HasRank L 1 ∧ IsVectorBundle (Limits.cokernel i)

open Scheme.Modules in
/-- The bundle of lines in `E` represents the line subbundles of its inverse images. The map `i`
is the universal line inclusion. A test line determines a unique lift to `P`, and it is
identified with the inverse image of `i` by an isomorphism commuting with the inclusions. -/
def IsProjectiveBundleOfLines {P S : Scheme.{u}} (p : P ⟶ S) (E : S.Modules)
    {L : P.Modules} (i : L ⟶ (pullback p).obj E) : Prop :=
  IsVectorBundle E ∧ IsLineSubbundle i ∧
    ∀ (T : Scheme.{u}) (f : T ⟶ S) (M : T.Modules) (j : M ⟶ (pullback f).obj E),
      IsLineSubbundle j →
        ∃! g : T ⟶ P, ∃ (h : g ≫ p = f) (e : M ≅ (pullback g).obj L),
          e.hom ≫ (pullback g).map i ≫ (pullbackComp g p).hom.app E ≫
            (pullbackCongr h).hom.app E = j

/-- A projective morphism factors over its base through a closed immersion into a projective
space, described as the bundle of lines in a finite free sheaf. -/
def IsProjectiveMorphism {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∃ (n : ℕ) (P : Scheme.{u}) (p : P ⟶ S) (L : P.Modules)
    (i : L ⟶ (Scheme.Modules.pullback p).obj (SheafOfModules.free (ULift.{u} (Fin (n + 1)))))
    (j : X ⟶ P),
    IsProjectiveBundleOfLines p _ i ∧ IsClosedImmersion j ∧ j ≫ p = f

open Scheme.Modules in
/-- Local coefficients of a rational section of a line bundle. The section is represented by
`s` on a nonempty open `U`. At each codimension-one point use a frame on an affine open `V`,
and a fraction `a / b` agreeing with `s` in that frame on a common nonempty open `W`. -/
def IsRationalSectionDivisor {Z : Scheme.{u}} [IsIntegral Z] [IsLocallyNoetherian Z]
    (L : Z.Modules) (D : AlgebraicCycle Z ℤ) : Prop :=
  ∃ (U : Z.Opens) (s : Γ(L, U)), Nonempty U ∧ s ≠ 0 ∧
    (∀ z : Z, Order.coheight z ≠ 1 → D z = 0) ∧
    ∀ z : Z, Order.coheight z = 1 →
      ∃ (V : Z.Opens) (_ : Nonempty V) (_ : z ∈ V) (_ : IsAffineOpen V)
        (e : Module.Basis (Fin 1) Γ(Z, V) Γ(L, V)) (a b : Γ(Z, V)),
        a ≠ 0 ∧ b ≠ 0 ∧
        D z = Z.ord (Z.germToFunctionField V a / Z.germToFunctionField V b) z ∧
        ∃ (W : Z.Opens) (_ : Nonempty W) (i : W ⟶ V) (j : W ⟶ U),
          Z.presheaf.map i.op b • L.presheaf.map j.op s =
            Z.presheaf.map i.op a • L.presheaf.map i.op (e 0)

/-- The first Chern operator on a closed integral generator is the class of the divisor of
a nonzero rational section of the restricted line bundle, pushed into the ambient scheme. -/
def IsFirstChernOperator {X : Scheme.{u}} [IsNoetherian X] (L : X.Modules)
    (c : AddMonoid.End (Group X)) : Prop :=
  HasRank L 1 ∧
    ∀ (Z : Scheme.{u}) (i : Z ⟶ X)
      [IsIntegral Z] [IsLocallyNoetherian Z] [IsClosedImmersion i],
      ∃ D : AlgebraicCycle Z ℤ,
        IsRationalSectionDivisor ((Scheme.Modules.pullback i).obj L) D ∧
          c (subvarietyClass i) = cycleClass (D.map i Order.height Order.height)

/-- The integral-preimage pullback: an integral closed generator pulls back to the class of
its scheme-theoretic preimage, with multiplicity one. This is the flat pullback formula for
positive-rank projective bundles and their composites, not for a general flat morphism. -/
def IsIntegralPreimagePullback {P S : Scheme.{u}} [IsNoetherian P] [IsNoetherian S]
    (p : P ⟶ S) (pull : Group S →+ Group P) : Prop :=
  ∀ (Z : Scheme.{u}) (i : Z ⟶ S) [IsIntegral Z] [IsClosedImmersion i],
    ∃ _ : IsIntegral (Limits.pullback p i),
      pull (subvarietyClass i) = subvarietyClass (Limits.pullback.fst p i)

/-- An additive operator is proper pushforward if its value on every cycle representative
is given by the cycle pushforward, including its residue field multiplicities. -/
def IsProperPushforwardOperator {K : Type u} [Field K] {X Y : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian Y] (s : Y ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType s] (f : X ⟶ Y) [IsProper f] (push : Group X →+ Group Y) : Prop :=
  ∀ D : AlgebraicCycle X ℤ,
    push (cycleClass D) = cycleClass (D.map f Order.height Order.height)

open Scheme.Modules in
/-- The `q`-th Segre operator is specified on each integral closed subscheme `Z` by pushing
`c₁(O(1))^(r - 1 + q)` from the projective bundle of the restriction to `Z`. The line convention
uses `-c₁(L)` for `c₁(O(1))`, where `L` is the tautological subbundle. -/
def IsSegreOperator {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s] (E : X.Modules) (r q : ℕ)
    (S : AddMonoid.End (Group X)) : Prop :=
  HasRank E r ∧ if r = 0 then S = if q = 0 then 1 else 0 else
    ∀ (Z : Scheme.{u}) (i : Z ⟶ X) [IsIntegral Z] [IsClosedImmersion i],
      ∃ (P : Scheme.{u}) (_ : IsNoetherian P) (_ : IsIntegral P) (p : P ⟶ Z)
        (_ : IsProper (p ≫ i)) (L : P.Modules) (j : L ⟶ (pullback p).obj ((pullback i).obj E))
        (c : AddMonoid.End (Group P)) (push : Group P →+ Group X),
        IsProjectiveBundleOfLines p ((pullback i).obj E) j ∧ IsFirstChernOperator L c ∧
          IsProperPushforwardOperator s (p ≫ i) push ∧
          S (subvarietyClass i) = push (((-c) ^ (r - 1 + q)) (subvarietyClass (𝟙 P)))

/-- Coefficient identities for the total Chern operator as the inverse of the total Segre
operator. Endomorphisms multiply by composition; this does not require a Chow ring product. -/
def AreInverseChernSegre {X : Scheme.{u}} [IsNoetherian X]
    (C S : ℕ → AddMonoid.End (Group X)) : Prop :=
  C 0 = 1 ∧
    ∀ k : ℕ, (∑ i ∈ Finset.range (k + 1), C i * S (k - i)) = if k = 0 then 1 else 0

/-- The Chern operators are the coefficients of the inverse of the total Segre operator.
Existence of the concrete additive operators is not built into this predicate. -/
def IsChernFamily {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s] (E : X.Modules) (r : ℕ)
    (C : ℕ → AddMonoid.End (Group X)) : Prop :=
  ∃ S : ℕ → AddMonoid.End (Group X),
    (∀ q, IsSegreOperator s E r q (S q)) ∧ AreInverseChernSegre C S

/-- A flag of subbundles of ranks `0, …, m` in the sheaf `V`. Inclusions are kept as
maps into `V`, so incidence can be tested by factoring through those maps. -/
structure BundleFlag {X : Scheme.{u}} (V : X.Modules) (m : ℕ) where
  /-- The subbundle of each rank. -/
  obj : Fin (m + 1) → X.Modules
  /-- Inclusion of each subbundle into the ambient bundle. -/
  incl : ∀ i, obj i ⟶ V
  /-- All the inclusions are monomorphisms. -/
  mono : ∀ i, Mono (incl i)
  /-- Each successive indicated rank is the corresponding integer. -/
  rank : ∀ i, HasRank (obj i) i.val
  /-- All the inclusions are locally split, with vector bundle quotients. -/
  quotientBundle : ∀ i, IsVectorBundle (Limits.cokernel (incl i))
  /-- A subbundle at a smaller index is contained in the one at the larger index. -/
  nested : ∀ (i j : Fin (m + 1)), i ≤ j → ∃ k : obj i ⟶ obj j, k ≫ incl j = incl i

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- The ambient bundle `E ⊕ zE ⊕ ⋯ ⊕ z^m E`. -/
noncomputable abbrev shiftBundle {S : Scheme.{u}} (E : S.Modules) (m : ℕ) : S.Modules :=
  Limits.biproduct (fun _ : Fin (m + 1) => E)

/-- Multiplication by `z` on the ambient bundle sends each copy to the next and kills the last. -/
noncomputable def bundleShift {S : Scheme.{u}} (E : S.Modules) (m : ℕ) :
    shiftBundle E m ⟶ shiftBundle E m :=
  ∑ k : Fin m, Limits.biproduct.π (fun _ => E) k.castSucc ≫
    Limits.biproduct.ι (fun _ => E) k.succ

open Scheme.Modules in
/-- The incidence equations on an arbitrary scheme over the base. The subbundle of rank `j + 1`
factors through the sum of the indicated degree-zero and shifted earlier pieces. -/
def IsIncidenceFlag {n m : ℕ} {S T : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (f : T ⟶ S)
    (W : BundleFlag ((pullback f).obj (shiftBundle E m)) m) : Prop :=
  ∀ j : Fin m,
    let k : Fin ((n - 1) + 1) := ⟨A.b j + 1, Nat.succ_lt_succ (hA.2 j)⟩
    let l : Fin (m + 1) := ⟨A.lambda j, by
      unfold ExtractionData.lambda
      exact (Nat.sub_le ..).trans_lt (j.isLt.trans (Nat.lt_succ_self _))⟩
    let a := (pullback f).map (F.incl k ≫ Limits.biproduct.ι (fun _ : Fin (m + 1) => E) 0)
    ∃ (g : W.obj j.succ ⟶ (pullback f).obj (F.obj k))
      (h : W.obj j.succ ⟶ W.obj l),
      g ≫ a + h ≫ W.incl l ≫ (pullback f).map (bundleShift E m) = W.incl j.succ

open Scheme.Modules in
/-- The scheme of flags satisfying the incidence equations represents those flags over the base.
The specified `W` is the universal incidence flag, compared after pullback as subbundles of
one common ambient sheaf. -/
def IsIncidenceFlagScheme {n m : ℕ} {S Y : Scheme.{u}} {E : S.Modules}
    (A : ExtractionData n m) (hA : A.Valid) (F : BundleFlag E (n - 1)) (p : Y ⟶ S)
    (W : BundleFlag ((pullback p).obj (shiftBundle E m)) m) : Prop :=
  IsIncidenceFlag A hA F p W ∧
    ∀ (T : Scheme.{u}) (f : T ⟶ S) (U : BundleFlag ((pullback f).obj (shiftBundle E m)) m),
      IsIncidenceFlag A hA F f U →
        ∃! g : T ⟶ Y, ∃ h : g ≫ p = f, ∀ j,
          ∃ e : U.obj j ≅ (pullback g).obj (W.obj j),
            e.hom ≫ (pullback g).map (W.incl j) ≫ (pullbackComp g p).hom.app _ ≫
              (pullbackCongr h).hom.app _ = U.incl j

open Scheme.Modules in
/-- A morphism is an iterated projective bundle with the given successive fiber dimensions.
The empty tower is an isomorphism over the base. Nonempty towers remember an actual
projective-bundle projection, with the bundle rank one greater than the fiber dimension. -/
inductive IsProjectiveTower {S : Scheme.{u}} : {Y : Scheme.{u}} → (Y ⟶ S) → List ℕ → Prop
  | nil {Y : Scheme.{u}} (p : Y ⟶ S) (hp : IsIso p) : IsProjectiveTower p []
  | step {Y Z : Scheme.{u}} {q : Z ⟶ S} {dims : List ℕ} {f : ℕ} (p : Y ⟶ Z)
      (E : Z.Modules) (L : Y.Modules) (i : L ⟶ (pullback p).obj E)
      (hE : HasRank E (f + 1)) (hp : IsProjectiveBundleOfLines p E i)
      (hq : IsProjectiveTower q dims) : IsProjectiveTower (p ≫ q) (dims ++ [f])

/-- Successive tautological line quotients of a flag, specified by their cokernel property. -/
def IsLineQuotientFamily {X : Scheme.{u}} {V : X.Modules} {m : ℕ} (W : BundleFlag V m)
    (L : Fin m → X.Modules) : Prop :=
  ∀ j : Fin m, ∃ k : W.obj j.castSucc ⟶ W.obj j.succ,
    k ≫ W.incl j.succ = W.incl j.castSucc ∧ Nonempty (Limits.cokernel k ≅ L j)

/-- Products of operator powers in increasing variable order, without a Chow ring instance. -/
def orderedPowers {A : Type*} [Monoid A] {m : ℕ} (u : Fin m → A)
    (a : Fin m →₀ ℕ) : A :=
  (List.ofFn fun j => u j ^ a j).prod

/-- Interpret an integer polynomial in the first Chern operators indexed by its variables. -/
def evalOperators {X : Scheme.{u}} [IsNoetherian X] {m : ℕ}
    (u : Fin m → AddMonoid.End (Group X)) (p : MvPolynomial (Fin m) ℤ) :
    AddMonoid.End (Group X) :=
  ∑ a ∈ p.support, p.coeff a • orderedPowers u a

/-- The residue of `D ζ^a` in the independent base-root variables, indexed from zero. -/
noncomputable def towerResidue {n m : ℕ} (A : ExtractionData n m) (hA : A.Valid)
    (a : Fin m →₀ ℕ) : MvPolynomial (Fin (n - 1)) ℤ :=
  let d := MvPolynomial.map MvPolynomial.constantCoeff (D A.b)
  ∑ v ∈ d.support, MvPolynomial.C (d.coeff v) *
    ∏ j, residuePower (A.b j)
      (fun k => MvPolynomial.X ⟨k.val, k.isLt.trans_le (Nat.succ_le_of_lt (hA.2 j))⟩)
      (a j + v j)

end TasepSchubert.Chow

end

/-! ## Degeneracy loci -/

@[expose] public section

namespace TasepSchubert

open AlgebraicGeometry CategoryTheory Chow

open scoped AlgebraicGeometry

universe u

/-- Fulton, *Intersection Theory*, §§3.1–3.2 and Theorem 3.2(a): Chern operators are the
inverse of the Segre series, and vanish in degrees above the bundle rank. -/
def ChernOperatorsInput : Prop :=
  ∀ {K : Type u} [Field K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s]
    (F : X.Modules) (r : ℕ), HasRank F r →
      ∃ C : ℕ → AddMonoid.End (Chow.Group X),
        IsChernFamily s F r C ∧ ∀ j, r < j → C j = 0

/-- On each affine trivialization, the dependency ideal of the sections is generated by the
maximal minors of their coordinate matrix (one column for each section). -/
def IsMaximalMinorsIdeal {X : Scheme.{u}} (F : X.Modules) {r k : ℕ}
    (sections : Fin k → Γ(F, ⊤)) (I : X.IdealSheafData) : Prop :=
  ∀ (U : X.affineOpens) (e : Module.Basis (Fin r) Γ(X, U.val) Γ(F, U.val)),
    I.ideal U = Ideal.span (Set.range fun rows : Fin k ↪ Fin r =>
      Matrix.det fun a b : Fin k =>
        e.repr (F.presheaf.map (homOfLE le_top : U.val ⟶ ⊤).op (sections b)) (rows a))

/-- Fulton, *Intersection Theory*, §1.5: the fundamental cycle is supported at the generic
points of the irreducible components and uses the lengths of the local rings there. -/
def IsFundamentalCycle {X : Scheme.{u}} (D : AlgebraicCycle X ℤ) : Prop :=
  ∀ x : X,
    (x ∈ genericPoints X →
      ∃ n : ℕ, Module.length (X.presheaf.stalk x) (X.presheaf.stalk x) = n ∧ D x = n) ∧
    (x ∉ genericPoints X → D x = 0)

/-- Fulton, *Intersection Theory*, Example 14.3.2(b,d), with the proper projection formula
(Theorem 3.2(c)). On an integral closed subvariety, the dependency scheme of `r - j + 1`
general sections of a generated rank-`r` bundle has codimension `j` or is empty there.
Its fundamental cycle, pushed into the ambient scheme, represents the Chern operator on the
subvariety class. The dependency scheme on the subvariety is the pullback of the one on `X`. -/
def ChernDegeneracyInput : Prop :=
  ∀ {K : Type u} [Field K] [Infinite K] {X : Scheme.{u}} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s]
    (F : X.Modules) (r : ℕ), HasRank F r → IsGloballyGenerated F →
    ∀ (C : ℕ → AddMonoid.End (Chow.Group X)), IsChernFamily s F r C →
    ∀ {Z : Scheme.{u}} [IsIntegral Z] (i : Z ⟶ X) [IsClosedImmersion i]
      (j : ℕ), 0 < j → j ≤ r →
        ∃ (sections : Fin (r - j + 1) → Γ(F, ⊤)) (I : X.IdealSheafData)
          (D : AlgebraicCycle (I.comap i).subscheme ℤ),
          IsMaximalMinorsIdeal (r := r) F sections I ∧ IsFundamentalCycle D ∧
          (∀ z : (I.comap i).subscheme, z ∈ genericPoints (I.comap i).subscheme →
            Order.height z + j = Order.height (genericPoint Z)) ∧
          C j (subvarietyClass i) =
            cycleClass (D.map ((I.comap i).subschemeι ≫ i) Order.height Order.height)

end TasepSchubert

end

/-! ## Flag varieties -/

@[expose] public section

namespace TasepSchubert

open AlgebraicGeometry CategoryTheory Chow

namespace FlagInputs

/-- The complex base point. -/
noncomputable abbrev Point : Scheme := Spec (CommRingCat.of ℂ)

/-- The trivial rank-`N` bundle on the complex base point. -/
noncomputable abbrev trivial (N : ℕ) : Point.Modules := SheafOfModules.free (Fin N)

open Scheme.Modules in
/-- The scheme `X` represents `ι`-tuples of complete flags in the trivial rank-`N` bundle.
Each test family is identified with pullback of the universal flags as subbundles. -/
def RepresentsFlags {ι : Type} {N : ℕ} {X : Scheme} (s : X ⟶ Point)
    (F : ι → BundleFlag ((pullback s).obj (trivial N)) N) : Prop :=
  (∀ a, IsIso ((F a).incl (Fin.last N))) ∧
    ∀ (T : Scheme) (t : T ⟶ Point)
      (G : ι → BundleFlag ((pullback t).obj (trivial N)) N),
      (∀ a, IsIso ((G a).incl (Fin.last N))) →
        ∃! g : T ⟶ X, ∃ h : g ≫ s = t, ∀ a j,
          ∃ e : (G a).obj j ≅ (pullback g).obj ((F a).obj j),
            e.hom ≫ (pullback g).map ((F a).incl j) ≫ (pullbackComp g s).hom.app _ ≫
              (pullbackCongr h).hom.app _ = (G a).incl j

/-- A smooth projective complex model of the product of `ι` complete flag varieties. -/
structure Model (ι : Type) (N : ℕ) where
  /-- The representing scheme. -/
  X : Scheme
  /-- Its morphism to the complex base point. -/
  s : X ⟶ Point
  /-- The model is Noetherian. -/
  [noetherian : IsNoetherian X]
  /-- The model is integral. -/
  [integral : IsIntegral X]
  /-- The model is smooth over the complex numbers. -/
  smooth : Smooth s
  /-- The model is projective over the complex numbers. -/
  projective : Chow.IsProjectiveMorphism s
  /-- The tautological family of flags. -/
  flag : ι → BundleFlag ((Scheme.Modules.pullback s).obj (trivial N)) N
  /-- The flagged scheme has the complete flag product universal property. -/
  represents : RepresentsFlags s flag
attribute [instance] Model.noetherian Model.integral

/-- Successive tautological quotients specify the Chern operators of their dual lines. -/
def IsTautologicalAction {ι : Type} {N : ℕ} (F : Model ι N)
    (c : ι → Fin N → AddMonoid.End (Chow.Group F.X)) : Prop :=
  ∃ L : ι → Fin N → F.X.Modules,
    (∀ a, IsLineQuotientFamily (F.flag a) (L a)) ∧
      ∀ a j, IsFirstChernOperator (L a j) (-c a j)

/-- The fundamental class of an integral scheme. -/
noncomputable def fundamental (X : Scheme) [IsNoetherian X] [IsIntegral X] : Chow.Group X :=
  subvarietyClass (𝟙 X)

/-- Evaluation on a fundamental class, in the order `x₁, …, x_N, u₁, …, u_N`.
The inputs below only use subscripts between `1` and `N`. -/
noncomputable def evalOnFundamental {X : Scheme} [IsNoetherian X] [IsIntegral X] {N : ℕ}
    (x u : Fin N → AddMonoid.End (Chow.Group X)) (p : WeightPoly) : Chow.Group X :=
  ∑ a ∈ p.support,
    p.coeff a • (((List.ofFn fun j => x j ^ a (Sum.inl (j.val + 1))).prod *
      (List.ofFn fun j => u j ^ a (Sum.inr (j.val + 1))).prod) (fundamental X))

/-- Only the variables `x₁, …, x_(n-1)` occur. -/
def UsesOnlyX (n : ℕ) (p : WeightPoly) : Prop :=
  ∀ v ∈ p.vars, ∃ k : ℕ, v = Sum.inl k ∧ 0 < k ∧ k < n

/-- Nonnegative expansion in the first alphabet in size `N`, using only the indicated variables. -/
def OneFlagExpansion (n N : ℕ) (p : WeightPoly) : Prop :=
  ∃ c : Equiv.Perm (Fin N) → ℕ, p = ∑ σ, c σ • schubertX σ ∧
    ∀ σ, c σ ≠ 0 → UsesOnlyX n (schubertX σ)

/-- Nonnegative product-Schubert expansion in size `N`, with both alphabets bounded by `n - 1`. -/
def TwoFlagExpansion (n N : ℕ) (p : WeightPoly) : Prop :=
  ∃ c : Equiv.Perm (Fin N) × Equiv.Perm (Fin N) → ℕ,
    p = ∑ στ, c στ • (schubertX στ.1 * schubertU στ.2) ∧
    ∀ στ, c στ ≠ 0 →
      UsesSchubertVariables n (schubertX στ.1) ∧ UsesSchubertVariables n (schubertU στ.2)

end FlagInputs

open FlagInputs

/-- Section 4.3 (Brion, Fulton, Manivel): one and two complete flag models with actual
Schubert-root actions exist. Effectivity implies a polynomial expansion in the same size
`N ≥ n + deg p`, hence stable Schubert positivity. The bounds exclude unused extra variables. -/
def FlagPositivityInput : Prop :=
  (∀ N : ℕ, ∃ (F : Model Unit N) (c : Unit → Fin N → AddMonoid.End (Chow.Group F.X)),
    IsTautologicalAction F c) ∧
  (∀ N : ℕ, ∃ (F : Model Bool N) (c : Bool → Fin N → AddMonoid.End (Chow.Group F.X)),
    IsTautologicalAction F c) ∧
  (∀ {n N : ℕ} (F : Model Unit N) (c : Unit → Fin N → AddMonoid.End (Chow.Group F.X)),
    IsTautologicalAction F c → ∀ p : WeightPoly, UsesOnlyX n p → n + p.totalDegree ≤ N →
      IsEffective (evalOnFundamental (c ()) (fun _ => 0) p) →
        OneFlagExpansion n N p ∧ SchubertPositive p) ∧
  (∀ {n N : ℕ} (F : Model Bool N) (c : Bool → Fin N → AddMonoid.End (Chow.Group F.X)),
    IsTautologicalAction F c → ∀ p : WeightPoly,
      UsesSchubertVariables n p → n + p.totalDegree ≤ N →
        IsEffective (evalOnFundamental (c false) (c true) p) →
          TwoFlagExpansion n N p ∧ SchubertProductPositive n p)

end TasepSchubert

end

/-! ## The theorem of Kim and Williams -/

@[expose] public section

namespace TasepSchubert

/-- Kim–Williams, *Schubert Polynomials, the Inhomogeneous TASEP, and Evil-Avoiding
Permutations*, IMRN (2023), Theorem 1.3: after specialization, removing the indicated
monomial leaves no further variable factor. Subscripts outside the displayed alphabet are
unused. -/
def KimWilliamsMonomial : Prop :=
  ∀ {n : ℕ}, 3 ≤ n → ∀ ψ : Equiv.Perm (Fin n) → WeightPoly, IsSteadyState ψ →
    ∀ w, ∃ q : WeightPoly, specializeUZero (ψ w) = specializeUZero (eta w) * q ∧
      ∀ p ∈ Finset.Icc 1 (n - 1), ¬xVar p ∣ q

end TasepSchubert

end

/-! ## Products of Schubert polynomials -/

@[expose] public section

namespace TasepSchubert

open MvPolynomial

/-- Positivity of the ordinary Schubert structure constants (Fulton, Manivel). -/
def SchubertProductInput : Prop :=
  ∀ {M N : ℕ} (σ : Equiv.Perm (Fin M)) (τ : Equiv.Perm (Fin N)),
    SchubertPositive (schubertX σ * schubertX τ)

end TasepSchubert

end

/-! ## The main results -/

@[expose] public section

namespace TasepSchubert.Challenge

/-- **`thm_main` — Theorem 2.1.** The canonical rate product is the largest product of jump
rates dividing the weight, and both the weight and its quotient by that product are positive in
the product of the two ordinary Schubert bases, given the Kim–Williams maximal monomial theorem,
Fulton's class of a degeneracy scheme, and positivity of effective classes on flag varieties. -/
theorem thm_main (hkw : KimWilliamsMonomial) (hd : ChernDegeneracyInput.{0})
    (hflag : FlagPositivityInput) {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n)) :
    ∃ F : WeightPoly, ψ w = eta w * F ∧
      (∀ a ∈ schubertRatePairs n, ¬jumpRate a.1 a.2 ∣ F) ∧
      ∀ f ∈ [F, ψ w], SchubertProductPositive n f :=
  sorry

/-- **`cor_lw` — Corollary 2.2.** Schubert positivity before and after removing the largest
monomial, given the inputs of Theorem 2.1 and nonnegativity of the coefficients of Schubert
polynomials. -/
theorem cor_lw (hkw : KimWilliamsMonomial) (hd : ChernDegeneracyInput.{0})
    (hflag : FlagPositivityInput)
    (hcoeff : ∀ {N : ℕ} (σ : Equiv.Perm (Fin N)) (d : (ℕ ⊕ ℕ) →₀ ℕ),
      0 ≤ (schubertX σ).coeff d)
    {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (w : Equiv.Perm (Fin n)) :
    ∃ F : WeightPoly, specializeUZero (ψ w) = specializeUZero (eta w) * F ∧
      (∀ p ∈ Finset.Icc 1 (n - 1), ¬xVar p ∣ F) ∧
      SchubertPositive (specializeUZero (ψ w)) ∧ SchubertPositive F :=
  sorry

/-- **`thm_marks` — Theorem 2.5.** After setting the second alphabet to zero, Schubert
positivity holds with all site exponents fixed, also after removing the specialized rate
factor, given Fulton's class of a degeneracy scheme, positivity of effective classes on flag
varieties, and nonnegativity of Schubert structure constants. -/
theorem thm_marks (hd : ChernDegeneracyInput.{0}) (hflag : FlagPositivityInput)
    (hmul : SchubertProductInput) {n : ℕ} (hn : 3 ≤ n)
    (ψ : Equiv.Perm (Fin n) → WeightPoly) (hψ : IsSteadyState ψ)
    (G : Equiv.Perm (Fin n) → SitePoly n) (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (γ : Fin n →₀ ℕ) :
    ∃ F : WeightPoly, specializeUZero ((G w).coeff γ) = specializeUZero (eta w) * F ∧
      SchubertPositive (specializeUZero ((G w).coeff γ)) ∧ SchubertPositive F :=
  sorry

/-- **`prop_formula` — Proposition 3.1.** The polynomial residue formula and its one-alphabet
coefficient formula. -/
theorem prop_formula {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
    (hψ : IsSteadyState ψ) (w : Equiv.Perm (Fin n))
    (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    let ms := canonicalMoves w
    let r : Fin ms.length → ℕ := fun j ↦ (ms.get j).r
    let b := residueBounds n r
    ∃ F : WeightPoly, ψ w = eta w * F ∧ F = formulaRhs n r ∧
      specializeUZero F = (D b * B n b).coeff (Finsupp.equivFunOnFinite.symm b) :=
  sorry

/-- **`prop_full` — Proposition 3.3.** The full spectral identity, with only the polynomial rate
denominator cleared. -/
theorem prop_full {n : ℕ} (hn : 3 ≤ n) (ψ : Equiv.Perm (Fin n) → WeightPoly)
    (hψ : IsSteadyState ψ) (G : Equiv.Perm (Fin n) → SitePoly n) (hG : IsSpectralFamily ψ G)
    (w : Equiv.Perm (Fin n)) (hw : w ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    let ms := canonicalMoves w
    (G w : SiteSeries n) = MvPowerSeries.C (eta w) *
      spectralRhs w (fun j : Fin ms.length ↦ (ms.get j).r) (fun j ↦ (ms.get j).h) :=
  sorry

/-- **`lem_dd` — Lemma 3.4.** Weighted divided differences equal the residue of the reflected
polynomial against the geometric series. -/
theorem lem_dd {A : Type*} [CommRing A] {n : ℕ} (r : Fin n) (hr : 1 ≤ r.val)
    (hrn : r.val + 2 ≤ n) (a : ℕ → A) (f : Polynomial A) (hf : f.natDegree ≤ n - 1) :
    (chainDD r.val (chainInput r a f) : MvPowerSeries (Fin n) A) =
      (chainDenominator r a : MvPowerSeries (Fin n) A) * ddRhs n r.val a f :=
  sorry

section IntersectionTheory

open AlgebraicGeometry CategoryTheory Chow

/-- **`lem_tower` — Lemma 4.2.** The relative incidence flags form a projective bundle tower
with successive dimensions `b_j - d_j`, and its proper pushforward is the stated residue. -/
theorem lem_tower {n m : ℕ} (hn : 3 ≤ n) (A : ExtractionData n m) (hA : A.Valid)
    {S : Scheme} [IsNoetherian S] (s : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth s] [IsSeparated s]
    {E : S.Modules} (F : BundleFlag E (n - 1)) (hF : IsIso (F.incl (Fin.last (n - 1)))) :
    ∃ (Y : Scheme) (_ : IsNoetherian Y) (p : Y ⟶ S) (_ : IsProper p)
      (W : BundleFlag ((Scheme.Modules.pullback p).obj (shiftBundle E m)) m)
      (L : Fin m → Y.Modules) (M : Fin (n - 1) → S.Modules)
      (c : Fin m → AddMonoid.End (Chow.Group Y))
      (u : Fin (n - 1) → AddMonoid.End (Chow.Group S))
      (pull : Chow.Group S →+ Chow.Group Y) (push : Chow.Group Y →+ Chow.Group S),
      IsIncidenceFlagScheme A hA F p W ∧
      IsProjectiveTower p (List.ofFn fun j => A.b j - A.d j) ∧
      IsLineQuotientFamily W L ∧ IsLineQuotientFamily F M ∧
      (∀ j, IsFirstChernOperator (L j) (c j)) ∧
      (∀ k, IsFirstChernOperator (M k) (u k)) ∧
      IsIntegralPreimagePullback p pull ∧ IsProperPushforwardOperator s p push ∧
      ∀ g : (Fin m →₀ ℕ) →₀ Chow.Group S,
        push (g.sum fun a ξ => (orderedPowers (fun j => -c j) a) (pull ξ)) =
          g.sum fun a ξ => evalOperators (fun k => -u k) (towerResidue A hA a) ξ :=
  sorry

/-- **`lem_effect` — Lemma 4.3.** Every Chern operator of a globally generated bundle preserves
the cone of effective classes on a smooth projective variety, given Fulton's class of a
degeneracy scheme. -/
theorem lem_effect (hd : ChernDegeneracyInput.{0}) {X : Scheme} [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of ℂ)) [Smooth s] (hX : Chow.IsProjectiveMorphism s)
    (F : X.Modules) (r : ℕ) (hF : HasRank F r) (hgen : IsGloballyGenerated F) :
    ∃ C : ℕ → AddMonoid.End (Chow.Group X), IsChernFamily s F r C ∧
      ∀ (j : ℕ) (a : Chow.Group X), IsEffective a → IsEffective (C j a) :=
  sorry

end IntersectionTheory

/-- **`lem_eta` — Lemma 4.4.** The multiplicities of the canonical rate product decrease in each
index. -/
theorem lem_eta {n : ℕ} (hn : 3 ≤ n) (w : Equiv.Perm (Fin n)) :
    (∀ p p' k, 1 ≤ p → p ≤ p' → p' < n → 1 ≤ k → k < n →
      etaExponent w p' k ≤ etaExponent w p k) ∧
    (∀ p k k', 1 ≤ p → p < n → 1 ≤ k → k ≤ k' → k' < n →
      etaExponent w p k' ≤ etaExponent w p k) :=
  sorry

end TasepSchubert.Challenge
