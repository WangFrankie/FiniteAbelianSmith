/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frankie Wang
-/

import FiniteAbelianSmith.PrimaryProfile

/-!
# Killed Profiles of Cyclic Product Decompositions

This file connects a mathlib finite abelian cyclic-product decomposition with
the primary killed-count profile used by the executable table classifier.
-/

namespace FiniteAbelianSmith

/-- The `p`-primary exponents read from a cyclic product decomposition
`Π i, Multiplicative (ZMod (n i))`. -/
noncomputable def primaryExponentsOfDecomposition {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : ι → ℕ) (p : ℕ) : List ℕ :=
  (Finset.univ : Finset ι).toList.map fun i => primeMultiplicity p (n i)

/-- The killed-cardinality profile of a finite abelian cyclic-product
decomposition is the profile `Σ min k eᵢ` of the associated `p`-primary
exponents.

This is the arithmetic/product-count bridge needed after applying mathlib's
finite abelian group structure theorem. -/
theorem killedCardProfile_eq_primaryExponentProfile_of_equiv_prod_multiplicative_zmod
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (hstructure : Nonempty (G ≃* ((i : ι) → Multiplicative (ZMod (n i)))))
    (p k : ℕ) :
    primeMultiplicity p (Fintype.card {x : G // x ^ (p ^ k) = 1}) =
      primaryExponentProfile (primaryExponentsOfDecomposition n p) k := by
  sorry

/-- The first finite difference of the killed-cardinality profile supplied by a
cyclic product decomposition is the abstract primary rank profile. -/
theorem killedCardRank_eq_primaryRankAtLeastOfDecomposition
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (hstructure : Nonempty (G ≃* ((i : ι) → Multiplicative (ZMod (n i)))))
    (p k : ℕ) :
    primeMultiplicity p (Fintype.card {x : G // x ^ (p ^ k) = 1}) -
        primeMultiplicity p (Fintype.card {x : G // x ^ (p ^ (k - 1)) = 1}) =
      primaryRankAtLeastOfExponents (primaryExponentsOfDecomposition n p) k := by
  rw [killedCardProfile_eq_primaryExponentProfile_of_equiv_prod_multiplicative_zmod
      hstructure,
    killedCardProfile_eq_primaryExponentProfile_of_equiv_prod_multiplicative_zmod hstructure]
  rfl

end FiniteAbelianSmith
