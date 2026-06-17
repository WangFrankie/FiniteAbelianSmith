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

/-- Transport the killed-by-`m` subtype across a multiplicative equivalence. -/
noncomputable def killedByPowerMulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (m : ℕ) :
    {x : G // x ^ m = 1} ≃ {y : H // y ^ m = 1} where
  toFun x := ⟨e x.1, by
    rw [← map_pow e x.1 m, x.2, map_one]
  ⟩
  invFun y := ⟨e.symm y.1, by
    apply e.injective
    rw [map_pow, e.apply_symm_apply, y.2, map_one]
  ⟩
  left_inv x := by
    ext
    simp
  right_inv y := by
    ext
    simp

/-- The killed-by-`m` subtype has the same cardinality across a multiplicative
equivalence.  This uses `Nat.card`, so the target need not carry a chosen
`Fintype` instance. -/
theorem natCard_killedByPower_eq_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (m : ℕ) :
    Nat.card {x : G // x ^ m = 1} = Nat.card {y : H // y ^ m = 1} := by
  exact Nat.card_congr (killedByPowerMulEquiv e m)

/-- The killed-by-`m` subtype of a dependent product is the dependent product of
the killed-by-`m` subtypes of the factors. -/
noncomputable def killedByPowerPiEquiv {ι : Type*} {A : ι → Type*}
    [∀ i, Group (A i)] (m : ℕ) :
    {x : ((i : ι) → A i) // x ^ m = 1} ≃ ((i : ι) → {a : A i // a ^ m = 1}) where
  toFun x i := ⟨x.1 i, by
    have h := congrFun x.2 i
    simpa using h
  ⟩
  invFun y := ⟨fun i => (y i).1, by
    funext i
    exact (y i).2
  ⟩
  left_inv x := by
    ext i
    rfl
  right_inv y := by
    ext i
    rfl

/-- The killed-by-`m` cardinality of a finite dependent product is the product
of the killed-by-`m` cardinalities of the factors. -/
theorem natCard_killedByPower_pi {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Group (A i)] (m : ℕ) :
    Nat.card {x : ((i : ι) → A i) // x ^ m = 1} =
      ∏ i, Nat.card {a : A i // a ^ m = 1} := by
  calc
    Nat.card {x : ((i : ι) → A i) // x ^ m = 1} =
        Nat.card ((i : ι) → {a : A i // a ^ m = 1}) := by
      exact Nat.card_congr (killedByPowerPiEquiv (A := A) m)
    _ = ∏ i, Nat.card {a : A i // a ^ m = 1} := Nat.card_pi

/-- Multiplicative killed elements of `Multiplicative (ZMod n)` are the same as
additive elements killed by scalar multiplication by `m`. -/
noncomputable def killedMultiplicativeZModEquivNsmulZero (n m : ℕ) :
    {x : Multiplicative (ZMod n) // x ^ m = 1} ≃ {a : ZMod n // m • a = 0} where
  toFun x := ⟨Multiplicative.toAdd x.1, by
    simpa using congrArg Multiplicative.toAdd x.2
  ⟩
  invFun a := ⟨Multiplicative.ofAdd a.1, by
    apply Multiplicative.toAdd.injective
    simp [a.2]
  ⟩
  left_inv x := by
    ext
    simp
  right_inv a := by
    ext
    simp

/-- For nonzero `n`, read `ZMod n` as representatives in `Fin n`. -/
noncomputable def zmodEquivFin (n : ℕ) [NeZero n] : ZMod n ≃ Fin n where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun a := (a.1 : ZMod n)
  left_inv x := by
    simp
  right_inv a := by
    ext
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt a.2]

/-- Additive elements killed by scalar multiplication by `m` are exactly the
representatives `a < n` such that `n ∣ m * a`. -/
noncomputable def nsmulZeroZModEquivFinDvd (n m : ℕ) [NeZero n] :
    {a : ZMod n // m • a = 0} ≃ {a : Fin n // n ∣ m * a.1} where
  toFun a := ⟨zmodEquivFin n a.1, by
    change n ∣ m * a.1.val
    apply (ZMod.natCast_eq_zero_iff (m * a.1.val) n).mp
    rw [Nat.cast_mul]
    rw [ZMod.natCast_zmod_val a.1]
    have h : m • a.1 = 0 := a.2
    rw [nsmul_eq_mul] at h
    exact h
  ⟩
  invFun a := ⟨(a.1.1 : ZMod n), by
    rw [nsmul_eq_mul]
    rw [← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff (m * a.1.1) n).mpr a.2
  ⟩
  left_inv a := by
    ext
    simp [zmodEquivFin]
  right_inv a := by
    ext
    simp [zmodEquivFin, ZMod.val_natCast, Nat.mod_eq_of_lt a.1.2]

private theorem dvd_mul_iff_div_gcd_dvd {n m a : ℕ} (hn : n ≠ 0) :
    n ∣ m * a ↔ n / n.gcd m ∣ a := by
  constructor
  · intro hdiv
    let d := n.gcd m
    let q := n / d
    let r := m / d
    have hdpos : 0 < d := Nat.pos_of_ne_zero (Nat.gcd_ne_zero_left hn)
    have hn_eq : q * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
    have hm_eq : r * d = m := Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
    have hcop : q.Coprime r := by
      dsimp [q, r, d]
      rw [Nat.Coprime]
      exact Nat.gcd_div_gcd_div_gcd_of_pos_left (m := m) (Nat.pos_of_ne_zero hn)
    rcases hdiv with ⟨c, hc⟩
    have hcancel : r * a = q * c := by
      apply Nat.eq_of_mul_eq_mul_right hdpos
      calc
        r * a * d = m * a := by nlinarith [hm_eq]
        _ = n * c := hc
        _ = q * c * d := by nlinarith [hn_eq]
    have hq : q ∣ r * a := ⟨c, hcancel⟩
    exact hcop.dvd_of_dvd_mul_left hq
  · intro hqa
    let d := n.gcd m
    let q := n / d
    have hdvdm : d ∣ m := Nat.gcd_dvd_right n m
    have hn_eq : q * d = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
    rcases hqa with ⟨t, ht⟩
    rcases hdvdm with ⟨r, hr⟩
    refine ⟨r * t, ?_⟩
    calc
      m * a = d * r * (q * t) := by rw [hr, ht]
      _ = q * d * (r * t) := by ring
      _ = n * (r * t) := by rw [hn_eq]

/-- Multiples of `n / gcd n m` below `n` are indexed by `Fin (gcd n m)`. -/
noncomputable def finGcdEquivFinDivGcdDvd (n m : ℕ) (hn : n ≠ 0) :
    Fin (n.gcd m) ≃ {a : Fin n // n / n.gcd m ∣ a.1} where
  toFun t := ⟨⟨(n / n.gcd m) * t.1, by
    have hqpos : 0 < n / n.gcd m :=
      Nat.div_gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hn)
    have hn_eq : (n / n.gcd m) * n.gcd m = n :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
    have hlt : (n / n.gcd m) * t.1 < (n / n.gcd m) * n.gcd m :=
      Nat.mul_lt_mul_of_pos_left t.2 hqpos
    rw [hn_eq] at hlt
    exact hlt
  ⟩, ⟨t.1, rfl⟩⟩
  invFun a := ⟨a.1.1 / (n / n.gcd m), by
    rcases a.2 with ⟨t, ht⟩
    have hqpos : 0 < n / n.gcd m :=
      Nat.div_gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hn)
    have hn_eq : (n / n.gcd m) * n.gcd m = n :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
    have hlt : (n / n.gcd m) * t < (n / n.gcd m) * n.gcd m := by
      rw [← ht]
      rw [hn_eq]
      exact a.1.2
    have htlt : t < n.gcd m := Nat.lt_of_mul_lt_mul_left hlt
    have hdiv : (n / n.gcd m) * t / (n / n.gcd m) = t := by
      rw [mul_comm]
      exact Nat.mul_div_left t hqpos
    rw [ht, hdiv]
    exact htlt
  ⟩
  left_inv t := by
    ext
    have hqpos : 0 < n / n.gcd m :=
      Nat.div_gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hn)
    have hdiv : (n / n.gcd m) * t.1 / (n / n.gcd m) = t.1 := by
      rw [mul_comm]
      exact Nat.mul_div_left t.1 hqpos
    exact hdiv
  right_inv a := by
    ext
    rcases a.2 with ⟨t, ht⟩
    have hqpos : 0 < n / n.gcd m :=
      Nat.div_gcd_pos_of_pos_left m (Nat.pos_of_ne_zero hn)
    have hdiv : (n / n.gcd m) * t / (n / n.gcd m) = t := by
      rw [mul_comm]
      exact Nat.mul_div_left t hqpos
    change (n / n.gcd m) * (a.1.1 / (n / n.gcd m)) = a.1.1
    rw [ht, hdiv]

/-- There are exactly `gcd n m` representatives `a < n` satisfying
`n ∣ m * a`. -/
theorem card_fin_mul_dvd_eq_gcd {n m : ℕ} (hn : n ≠ 0) :
    Fintype.card {a : Fin n // n ∣ m * a.1} = n.gcd m := by
  let e₁ : {a : Fin n // n ∣ m * a.1} ≃ {a : Fin n // n / n.gcd m ∣ a.1} :=
    Equiv.subtypeEquivRight fun a : Fin n =>
      dvd_mul_iff_div_gcd_dvd (n := n) (m := m) (a := a.1) hn
  calc
    Fintype.card {a : Fin n // n ∣ m * a.1} =
        Fintype.card {a : Fin n // n / n.gcd m ∣ a.1} := Fintype.card_congr e₁
    _ = Fintype.card (Fin (n.gcd m)) :=
      Fintype.card_congr (finGcdEquivFinDivGcdDvd n m hn).symm
    _ = n.gcd m := by simp

/-- The kernel of multiplication by `m` on `ZMod n` has order `gcd n m`. -/
theorem natCard_nsmul_eq_zero_zmod_eq_gcd {n m : ℕ} (hn : n ≠ 0) :
    Nat.card {a : ZMod n // m • a = 0} = n.gcd m := by
  letI : NeZero n := ⟨hn⟩
  rw [Nat.card_congr (nsmulZeroZModEquivFinDvd n m)]
  rw [Nat.card_eq_fintype_card]
  exact card_fin_mul_dvd_eq_gcd hn

/-- The killed-by-`m` subgroup of a cyclic factor of order `n` has order
`gcd n m`. -/
theorem natCard_killed_multiplicative_zmod_eq_gcd {n m : ℕ} (hn : n ≠ 0) :
    Nat.card {x : Multiplicative (ZMod n) // x ^ m = 1} = n.gcd m := by
  rw [Nat.card_congr (killedMultiplicativeZModEquivNsmulZero n m)]
  exact natCard_nsmul_eq_zero_zmod_eq_gcd hn

/-- The gcd of `n` with `p ^ k` has the expected `p`-power size. -/
theorem gcd_prime_pow_eq_pow_min_primeMultiplicity {p : ℕ} (hp : p.Prime) {n : ℕ}
    (hn : n ≠ 0) (k : ℕ) :
    n.gcd (p ^ k) = p ^ min k (primeMultiplicity p n) := by
  apply Nat.eq_of_factorization_eq
  · exact Nat.gcd_ne_zero_left hn
  · exact pow_ne_zero _ hp.ne_zero
  intro q
  rw [Nat.factorization_gcd hn (pow_ne_zero k hp.ne_zero)]
  rw [Nat.Prime.factorization_pow hp]
  rw [Nat.Prime.factorization_pow hp]
  by_cases hq : q = p
  · subst q
    simp [primeMultiplicity, Nat.primeFactorsList_count_eq, min_comm]
  · simp [Finsupp.single_eq_of_ne hq, primeMultiplicity, Nat.primeFactorsList_count_eq]

/-- In a cyclic factor of order `n`, the subgroup killed by `p ^ k` has size
`p ^ min k (v_p n)`. -/
theorem natCard_killed_multiplicative_zmod_eq_pow_min_primeMultiplicity
    {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    Nat.card {x : Multiplicative (ZMod n) // x ^ (p ^ k) = 1} =
      p ^ min k (primeMultiplicity p n) := by
  rw [natCard_killed_multiplicative_zmod_eq_gcd hn]
  exact gcd_prime_pow_eq_pow_min_primeMultiplicity hp hn k

/-- The `p`-adic killed-cardinality profile of the product of cyclic factors is
the profile attached to the `p`-primary exponents of the orders. -/
theorem primeMultiplicity_prod_natCard_killed_multiplicative_zmod
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    primeMultiplicity p
        (∏ i, Nat.card {x : Multiplicative (ZMod (n i)) // x ^ (p ^ k) = 1}) =
      primaryExponentProfile (primaryExponentsOfDecomposition n p) k := by
  unfold primeMultiplicity
  rw [Nat.primeFactorsList_count_eq]
  rw [Nat.factorization_prod_apply]
  · rw [show primaryExponentProfile (primaryExponentsOfDecomposition n p) k =
        ∑ i, min k ((n i).primeFactorsList.count p) by
        simp [primaryExponentProfile, primaryExponentsOfDecomposition, primeMultiplicity]]
    apply Finset.sum_congr rfl
    intro i _
    rw [natCard_killed_multiplicative_zmod_eq_pow_min_primeMultiplicity hp (n := n i) (hn i)]
    rw [Nat.Prime.factorization_pow hp]
    simp [primeMultiplicity, Nat.primeFactorsList_count_eq]
  · intro i _
    rw [natCard_killed_multiplicative_zmod_eq_pow_min_primeMultiplicity hp (n := n i) (hn i)]
    exact pow_ne_zero _ hp.ne_zero

/-- The killed-cardinality profile of a finite abelian cyclic-product
decomposition is the profile `Σ min k eᵢ` of the associated `p`-primary
exponents.

This is the arithmetic/product-count bridge needed after applying mathlib's
finite abelian group structure theorem. -/
theorem killedCardProfile_eq_primaryExponentProfile_of_equiv_prod_multiplicative_zmod
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (hn : ∀ i, n i ≠ 0)
    (hstructure : Nonempty (G ≃* ((i : ι) → Multiplicative (ZMod (n i)))))
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    primeMultiplicity p (Fintype.card {x : G // x ^ (p ^ k) = 1}) =
      primaryExponentProfile (primaryExponentsOfDecomposition n p) k := by
  classical
  rcases hstructure with ⟨e⟩
  rw [← Nat.card_eq_fintype_card]
  rw [natCard_killedByPower_eq_of_mulEquiv e (p ^ k)]
  rw [natCard_killedByPower_pi (A := fun i : ι => Multiplicative (ZMod (n i))) (p ^ k)]
  exact primeMultiplicity_prod_natCard_killed_multiplicative_zmod n hn hp k

/-- The first finite difference of the killed-cardinality profile supplied by a
cyclic product decomposition is the abstract primary rank profile. -/
theorem killedCardRank_eq_primaryRankAtLeastOfDecomposition
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (hn : ∀ i, n i ≠ 0)
    (hstructure : Nonempty (G ≃* ((i : ι) → Multiplicative (ZMod (n i)))))
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    primeMultiplicity p (Fintype.card {x : G // x ^ (p ^ k) = 1}) -
        primeMultiplicity p (Fintype.card {x : G // x ^ (p ^ (k - 1)) = 1}) =
      primaryRankAtLeastOfExponents (primaryExponentsOfDecomposition n p) k := by
  rw [killedCardProfile_eq_primaryExponentProfile_of_equiv_prod_multiplicative_zmod
      hn hstructure hp,
    killedCardProfile_eq_primaryExponentProfile_of_equiv_prod_multiplicative_zmod
      hn hstructure hp]
  rfl

end FiniteAbelianSmith
