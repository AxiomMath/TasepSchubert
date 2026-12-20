/-
Copyright (c) 2026 Colin Defant. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Defant
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Order.SupIndep
public import Mathlib.RingTheory.Nullstellensatz
public import TasepSchubert.Defs.AffineGeometry
public import TasepSchubert.Defs.Incidence
public import TasepSchubert.Defs.Moves

/-!
# Affine coordinates of the TASEP incidence images

The ideals are the vanishing ideals of the actual forgetful images. A rational inverse
is expressed by frames of the recovered flag steps whose entries are rational functions of
the matrix entries. All denominators are nonvanishing on a common principal open. The maximal
minors give the Plücker coordinates. Density in the incidence is expressed on its lift to
ordered frames, the Stiefel presentation of the product of Grassmannians.
-/

@[expose] public section

noncomputable section

namespace TasepSchubert.MatrixLocus

open scoped BigOperators

/-- The number of moves in the canonical encoding. -/
abbrev moveNumber {n : ℕ} (w : Equiv.Perm (Fin n)) := (canonicalMoves w).length

/-- The moved label of each canonical move. -/
def movedLabel {n : ℕ} (w : Equiv.Perm (Fin n)) (j : Fin (moveNumber w)) : Fin n :=
  ((canonicalMoves w).get j).h

/-- Regard `lambda_j`, the number of earlier excluded steps, as a flag index. -/
def lambdaIndex {n m : ℕ} (a : ExtractionData n m) (j : Fin m) : Fin (m + 1) :=
  ⟨a.lambda j, (Nat.sub_le j.val (a.d j)).trans_lt (Nat.lt_succ_of_lt j.isLt)⟩

/-- Regard `q_c`, a count of moves, as a flag index. -/
def siteIndex {n m : ℕ} (a : ExtractionData n m) (c : Fin n) : Fin (m + 1) :=
  ⟨a.q c, Nat.lt_succ_of_le (card_finset_fin_le _)⟩

/-- The flags of the tower attached to the canonical move sequence of `w`. -/
abbrev Flag {n : ℕ} (w : Equiv.Perm (Fin n)) :=
  TowerFlag n (moveNumber w) (extractionData w).b (lambdaIndex (extractionData w))

/-- The actual pairs of a matrix tuple and a flag satisfying the canonical incidence. -/
def incidence {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Set (MatrixTuple n (moveNumber w) × Flag w) :=
  let a := extractionData w
  incidenceZ a.b a.d (lambdaIndex a)

/-- The image of the actual matrix incidence projection, in tuple notation. -/
def matrixImage {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (MatrixTuple n (moveNumber w)) :=
  Prod.fst '' incidence w

/-- The codimension predicted for the matrix image, the sum of the canonical move types. -/
def expectedCodimension {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ∑ j : Fin (moveNumber w), ((canonicalMoves w).get j).r

/-- A matrix entry, indexed by its matrix degree, row, and column. -/
abbrev MatrixCoordinate (n m : ℕ) := Fin (m + 1) × Fin (n - 1) × Fin (n - 1)

/-- Read a tuple of matrices as a point of affine space with one coordinate per entry. -/
def matrixCoordinates {n m : ℕ} (M : MatrixTuple n m) (i : MatrixCoordinate n m) : ℂ :=
  M i.1 i.2.1 i.2.2

/-- The reduced ideal of the canonical projected matrix locus. -/
def matrixIdeal {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Ideal (MvPolynomial (MatrixCoordinate n (moveNumber w)) ℂ) :=
  AffineGeometry.imageIdeal (matrixCoordinates '' matrixImage w)

/-- A multidegree of the actual matrix locus in the two alphabets. -/
def HasMatrixMultidegree {n : ℕ} (w : Equiv.Perm (Fin n))
    (P : MvPolynomial (AffineGeometry.MatrixBasis n) ℤ) : Prop :=
  AffineGeometry.HasMatrixMultidegree (fun i ↦ i.2.1) (fun i ↦ i.2.2) (matrixIdeal w) P

/-- Coordinates of all vectors in a frame for each positive flag step. -/
abbrev FrameCoordinate (n m : ℕ) :=
  Σ j : Fin m, Fin (j.val + 1) × (Fin (m + 1) × Fin (n - 1))

/-- A collection of ordered frames for the positive steps of an actual flag. Each frame
is an independent spanning family in the fixed ambient space. -/
def IsFrameFor {n : ℕ} {w : Equiv.Perm (Fin n)} (W : Flag w)
    (v : FrameCoordinate n (moveNumber w) → ℂ) : Prop :=
  ∀ j : Fin (moveNumber w),
    let vectors : Fin (j.val + 1) → ShiftSpace n (moveNumber w) := fun a i ↦ v ⟨j, a, i⟩
    LinearIndependent ℂ vectors ∧ Submodule.span ℂ (Set.range vectors) = W.space j.succ

/-- The affine-frame lift of the incidence above a set of matrices `S`. Positive flag steps
are recorded by all their ordered bases, not by an arbitrarily chosen representative. -/
def framedIncidence {n : ℕ} (w : Equiv.Perm (Fin n))
    (S : Set (MatrixTuple n (moveNumber w))) :
    Set ((MatrixCoordinate n (moveNumber w) ⊕ FrameCoordinate n (moveNumber w)) → ℂ) :=
  {p | ∃ M ∈ S, ∃ W : Flag w, (M, W) ∈ incidence w ∧
    (fun i ↦ p (.inl i)) = matrixCoordinates M ∧ IsFrameFor W (fun i ↦ p (.inr i))}

/-- A dense principal open of the matrix image has full inverse image dense in the incidence,
and on that open the projection is inverted by a flag given by rational frame entries.
The inverse agrees with the successive kernel intersections of the paper. -/
def HasRationalIncidenceInverse {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ∃ (g : MvPolynomial (MatrixCoordinate n (moveNumber w)) ℂ)
      (f : FrameCoordinate n (moveNumber w) →
        MvPolynomial (MatrixCoordinate n (moveNumber w)) ℂ),
    let evalAt (M : MatrixTuple n (moveNumber w)) := MvPolynomial.eval (matrixCoordinates M)
    let U := {M ∈ matrixImage w | evalAt M g ≠ 0}
    U.Nonempty ∧ AffineGeometry.imageIdeal (matrixCoordinates '' U) = matrixIdeal w ∧
    AffineGeometry.imageIdeal (framedIncidence w U) =
      AffineGeometry.imageIdeal (framedIncidence w Set.univ) ∧
    ∀ M ∈ U, ∃ W : Flag w,
      (M, W) ∈ incidence w ∧ (∀ W', (M, W') ∈ incidence w → W' = W) ∧
      IsFrameFor W (fun i ↦ evalAt M (f i) / evalAt M g) ∧
      ∀ j : Fin (moveNumber w),
        let a := extractionData w
        W.space j.succ = recoverySpace M (n - 1 - a.d j)
          (towerBound (a.b j) (W.space (lambdaIndex a j)))

/-- The site space obtained from the canonical moved labels and the suffix of `w`. -/
abbrev canonicalSiteSpace {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n) :=
  siteSpace w (movedLabel w) c

/-- The site space is an internal direct sum of coordinate-flag steps in distinct degrees. -/
def IsDegreeFlagSum {n m : ℕ} (V : Submodule ℂ (ShiftSpace n m)) : Prop :=
  ∃ a : Fin (m + 1) → Fin n,
    V = (⨆ l, degreeFlag n m l (a l).val) ∧ iSupIndep (fun l ↦ degreeFlag n m l (a l).val)

/-- Coordinates actually present in the vector summand at a site, with degree retained. -/
abbrev SiteVectorCoordinate {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n) :=
  {i : Fin (moveNumber w + 1) × Fin (n - 1) //
    i.1.val < siteMultiplicity w (movedLabel w) c (i.2.castLE (Nat.sub_le n 1)).rev}

/-- Coordinates of the dual of the row space `U_{p_c}` at a site. -/
abbrev SiteCovectorCoordinate {n : ℕ} (w : Equiv.Perm (Fin n)) (c : Fin n) :=
  {p : Fin (n - 1) // p.val < (extractionData w).p c}

/-- One index for each matrix entry, site-vector coordinate, or site-covector coordinate. -/
abbrev MarkedCoordinate {n : ℕ} (w : Equiv.Perm (Fin n)) :=
  MatrixCoordinate n (moveNumber w) ⊕
    (Σ c : Fin n, SiteVectorCoordinate w c) ⊕ (Σ c : Fin n, SiteCovectorCoordinate w c)

/-- The signed direction-weight kind of each actual marked coordinate. Only the weight,
not the coordinate index, forgets the degrees of matrix and site-vector coordinates. -/
def markedWeightKind {n : ℕ} {w : Equiv.Perm (Fin n)} :
    MarkedCoordinate w → AffineGeometry.MarkedWeightKind n
  | .inl i => .matrix i.2.1 i.2.2
  | .inr (.inl ⟨c, i⟩) => .vector c i.val.2
  | .inr (.inr ⟨c, p⟩) => .covector c p.val

/-- A coordinate basis vector of `U_{p_c}` on which its dual may be evaluated. -/
def siteRowVector {n : ℕ} {w : Equiv.Perm (Fin n)} {c : Fin n}
    (p : SiteCovectorCoordinate w c) : coordinateFlag n ((extractionData w).p c) :=
  ⟨Pi.single p.val 1, Pi.mem_spanSubset_iff.mpr fun i hi ↦
    Pi.single_eq_of_ne (fun h : i = p.val ↦ hi (h.symm ▸ p.property)) 1⟩

/-- The marked ambient space for the canonical move data. -/
abbrev MarkedAmbient {n : ℕ} (w : Equiv.Perm (Fin n)) :=
  MarkedMatrixSpace w (movedLabel w) (extractionData w).p

/-- Read exactly the coordinates in the marked ambient space, evaluating the covectors
on the coordinate basis of their row subspaces. -/
def markedCoordinates {n : ℕ} {w : Equiv.Perm (Fin n)} (M : MarkedAmbient w) :
    MarkedCoordinate w → ℂ
  | .inl i => matrixCoordinates M.1 i
  | .inr (.inl ⟨c, i⟩) => ((M.2 c).1 : ShiftSpace n (moveNumber w)) i.val
  | .inr (.inr ⟨c, p⟩) => (M.2 c).2 (siteRowVector (w := w) p)

/-- The actual marked incidence image obtained by forgetting the flag. -/
def markedImage {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (MarkedAmbient w) :=
  let a := extractionData w
  markedMatrixLocus a.b a.d (lambdaIndex a) w (movedLabel w) a.p (siteIndex a)

/-- The reduced ideal of the canonical projected marked locus. -/
def markedIdeal {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Ideal (MvPolynomial (MarkedCoordinate w) ℂ) :=
  AffineGeometry.imageIdeal (markedCoordinates (w := w) '' markedImage w)

/-- A marked multidegree in the original signed direction characters. The matrix coordinates
have weight `x_p + u_k`, the vectors `ω_c - u_k`, and the covectors `ω_c + x_p`. -/
def HasMarkedMultidegree {n : ℕ} (w : Equiv.Perm (Fin n))
    (P : MvPolynomial (AffineGeometry.MarkedBasis n) ℤ) : Prop :=
  AffineGeometry.HasTorusMultidegree (fun i ↦ (markedWeightKind (w := w) i).weight)
    (markedIdeal w) (AffineGeometry.markedCharacterChange n) P

end TasepSchubert.MatrixLocus
