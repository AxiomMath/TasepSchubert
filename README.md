[![](logo.svg)](https://axiommath.ai/)

# Schubert Positivity for the Inhomogeneous TASEP on a Ring

This is a Lean formalization of the 9 numbered results of Colin Defant's paper *Schubert Positivity for the Inhomogeneous TASEP on a Ring*.

## Main Results

* Theorem 2.1 (`thm_main`). The product `η_w` of jump rates is the largest product of jump rates dividing the steady-state weight `ψ_w`, and both `ψ_w` and `ψ_w / η_w` are Schubert positive in the two alphabets, assuming facts (1), (2), and (3) below.
* Corollary 2.2 (`cor_lw`). After setting `u = 0`, both `ψ_w` and its quotient by the specialized `η_w` are Schubert positive, assuming facts (1), (2), (3), and (5) below.
* Theorem 2.5 (`thm_marks`). After setting `u = 0`, Schubert positivity holds with all site exponents fixed, also after removing the specialized rate factor, assuming facts (2), (3), and (4) below.
* Proposition 3.1 (`prop_formula`). For `w` beginning with `1`, the residue formula for `ψ_w / η_w` and its coefficient formula after setting `u = 0`.
* Proposition 3.3 (`prop_full`). For `w` beginning with `1`, the spectral formula for the site generating function `G_w`, with only the polynomial rate denominator cleared.
* Lemma 3.4 (`lem_dd`). Weighted divided differences along a chain equal the residue of the reflected polynomial against the geometric series.
* Lemma 4.2 (`lem_tower`). The relative incidence flags form a tower of projective bundles, and its proper pushforward is the stated residue.
* Lemma 4.3 (`lem_effect`). Every Chern operator of a globally generated bundle on a smooth projective variety preserves effective classes, assuming fact (2) below.
* Lemma 4.4 (`lem_eta`). The multiplicities of the jump rates in `η_w` decrease weakly in each index.

The 5 facts from the literature are stated in Lean and taken as hypotheses of the theorems that use them, never as axioms.

1. The maximal monomial theorem of Kim and Williams (*Schubert Polynomials, the Inhomogeneous TASEP, and Evil-Avoiding Permutations*, IMRN 2023, Theorem 1.3).
2. The class of a degeneracy scheme of general sections of a globally generated bundle (Fulton, *Intersection Theory*, Example 14.3.2).
3. Positivity of effective classes on a complete flag variety and on a product of two, in the Schubert basis (Brion, *Lectures on the geometry of flag varieties*, Fulton, *Intersection Theory*, and Manivel, *Symmetric Functions, Schubert Polynomials and Degeneracy Loci*).
4. Nonnegativity of the structure constants of Schubert polynomials (Fulton, *Intersection Theory*, and Manivel, *Symmetric Functions, Schubert Polynomials and Degeneracy Loci*).
5. Nonnegativity of the coefficients of Schubert polynomials (Manivel, *Symmetric Functions, Schubert Polynomials and Degeneracy Loci*).

In Lean the bundle `V` of Section 4.1 is `E ⊗ ℂ[z]/(z^{m+1})`, while the paper uses `z^m`. No result is affected, because each `W_j` lies in `E ⊕ zE ⊕ ⋯ ⊕ z^{j-1}E`.

See [§Formal Challenge](#formal-challenge) for a formal certificate.

## Dependencies

This depends on [Mathlib](https://github.com/leanprover-community/mathlib4) and on Axiom Math's repository [Stacks](https://github.com/AxiomMath/Stacks).

## Formal Challenge

A formal challenge file certifying that this repository does formalize the results claimed above is located at [Challenge/Basic.lean](Challenge/Basic.lean). This file only depends on Mathlib. It contains formal statements of [§Main Results](#main-results) with `sorry` as proof.

This repository can be verified against the formal challenge with the Lean comparator on a Linux machine. First follow the instructions at https://github.com/leanprover/comparator to install `comparator`. Then run the following command.
```
lake env comparator Comparator/comparator.json
```

The comparator has not yet been run on this repository.
