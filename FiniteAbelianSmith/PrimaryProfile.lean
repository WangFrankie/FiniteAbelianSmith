/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frankie Wang
-/

import FiniteAbelianSmith.KilledCounts

/-!
# Primary Exponent Profiles

This file contains the pure list/number-theory layer behind the killed-count
classifier for finite abelian `p`-primary components.

For cyclic factors with exponents `eᵢ`, the killed-by-`p ^ k` cardinality has
`p`-adic logarithm `Σ i, min k eᵢ`.  The first finite difference counts factors
with exponent at least `k`; the second finite difference counts factors with
exponent exactly `k`.
-/

namespace FiniteAbelianSmith

/-- Count exponents at least `k`. -/
def exponentCountAtLeast (exps : List ℕ) (k : ℕ) : ℕ :=
  (exps.filter fun e => decide (k ≤ e)).length

/-- Count exponents exactly equal to `k`. -/
def exponentCountEq (exps : List ℕ) (k : ℕ) : ℕ :=
  (exps.filter fun e => decide (e = k)).length

/-- The killed-count logarithm profile attached to a list of primary exponents. -/
def primaryExponentProfile (exps : List ℕ) (k : ℕ) : ℕ :=
  (exps.map fun e => min k e).sum

/-- The first finite difference of a primary exponent profile. -/
def primaryRankAtLeastOfExponents (exps : List ℕ) (k : ℕ) : ℕ :=
  primaryExponentProfile exps k - primaryExponentProfile exps (k - 1)

/-- The second finite difference of a primary exponent profile. -/
def primaryExactRankOfExponents (exps : List ℕ) (k : ℕ) : ℕ :=
  primaryRankAtLeastOfExponents exps k - primaryRankAtLeastOfExponents exps (k + 1)

/-- Elementary divisors recovered from an abstract primary exponent profile. -/
def primaryPowersOfExponentProfile (p bound : ℕ) (exps : List ℕ) : List ℕ :=
  (positiveIndices bound).flatMap fun k =>
    List.replicate (primaryExactRankOfExponents exps k) (p ^ k)

private theorem add_sub_add_eq_sub_add_sub {a b c d : ℕ} (hb : b ≤ a) (hd : d ≤ c) :
    a + c - (b + d) = (a - b) + (c - d) := by
  omega

private theorem profile_step (e k : ℕ) (hk : 0 < k) :
    min k e - min (k - 1) e = if k ≤ e then 1 else 0 := by
  split_ifs with hke
  · have hpredle : k - 1 ≤ e := le_trans (Nat.sub_le k 1) hke
    rw [min_eq_left hke, min_eq_left hpredle]
    omega
  · have hek : e ≤ k - 1 := by omega
    have hek' : e ≤ k := le_trans hek (Nat.sub_le k 1)
    rw [min_eq_right hek', min_eq_right hek]
    omega

private theorem primaryExponentProfile_monotone_pred (exps : List ℕ) {k : ℕ} :
    primaryExponentProfile exps (k - 1) ≤ primaryExponentProfile exps k := by
  unfold primaryExponentProfile
  exact List.sum_le_sum (by
    intro x _
    exact min_le_min_right x (Nat.sub_le k 1))

/-- The first finite difference of the profile counts exponents at least `k`. -/
theorem primaryRankAtLeastOfExponents_eq_exponentCountAtLeast :
    ∀ (exps : List ℕ) {k : ℕ}, 0 < k →
      primaryRankAtLeastOfExponents exps k = exponentCountAtLeast exps k
  | [], _, _ => by
      simp [primaryRankAtLeastOfExponents, primaryExponentProfile, exponentCountAtLeast]
  | e :: exps, k, hk => by
      rw [primaryRankAtLeastOfExponents, primaryExponentProfile, primaryExponentProfile]
      simp only [List.map_cons, List.sum_cons]
      rw [add_sub_add_eq_sub_add_sub]
      · rw [profile_step e k hk]
        change (if k ≤ e then 1 else 0) + primaryRankAtLeastOfExponents exps k =
          exponentCountAtLeast (e :: exps) k
        rw [primaryRankAtLeastOfExponents_eq_exponentCountAtLeast exps hk]
        by_cases hke : k ≤ e
        · simp [exponentCountAtLeast, hke]
          omega
        · simp [exponentCountAtLeast, hke]
      · exact min_le_min_right e (Nat.sub_le k 1)
      · exact primaryExponentProfile_monotone_pred exps

private theorem exponentCountAtLeast_cons (e : ℕ) (exps : List ℕ) (k : ℕ) :
    exponentCountAtLeast (e :: exps) k =
      (if k ≤ e then 1 else 0) + exponentCountAtLeast exps k := by
  by_cases h : k ≤ e
  · simp [exponentCountAtLeast, h]
    omega
  · simp [exponentCountAtLeast, h]

private theorem exponentCountEq_cons (e : ℕ) (exps : List ℕ) (k : ℕ) :
    exponentCountEq (e :: exps) k = (if e = k then 1 else 0) + exponentCountEq exps k := by
  by_cases h : e = k
  · simp [exponentCountEq, h]
    omega
  · simp [exponentCountEq, h]

private theorem exponentCountAtLeast_succ_le :
    ∀ (exps : List ℕ) (k : ℕ),
      exponentCountAtLeast exps (k + 1) ≤ exponentCountAtLeast exps k
  | [], _ => by simp [exponentCountAtLeast]
  | e :: exps, k => by
      rw [exponentCountAtLeast_cons, exponentCountAtLeast_cons]
      refine Nat.add_le_add ?_ (exponentCountAtLeast_succ_le exps k)
      split_ifs <;> omega

private theorem exponent_indicator_sub_succ (e k : ℕ) :
    (if k ≤ e then 1 else 0) - (if k + 1 ≤ e then 1 else 0) =
      if e = k then 1 else 0 := by
  by_cases hek : e = k
  · subst e
    simp
  · by_cases hke : k ≤ e
    · have hs : k + 1 ≤ e := by omega
      simp [hke, hs, hek]
    · have hs : ¬ k + 1 ≤ e := by omega
      simp [hke, hs, hek]

/-- Adjacent first differences count exponents exactly equal to `k`. -/
theorem exponentCountAtLeast_sub_succ_eq_exponentCountEq :
    ∀ (exps : List ℕ) (k : ℕ),
      exponentCountAtLeast exps k - exponentCountAtLeast exps (k + 1) = exponentCountEq exps k
  | [], _ => by simp [exponentCountAtLeast, exponentCountEq]
  | e :: exps, k => by
      rw [exponentCountAtLeast_cons, exponentCountAtLeast_cons, exponentCountEq_cons]
      rw [add_sub_add_eq_sub_add_sub]
      · rw [exponent_indicator_sub_succ e k,
          exponentCountAtLeast_sub_succ_eq_exponentCountEq exps k]
      · split_ifs <;> omega
      · exact exponentCountAtLeast_succ_le exps k

/-- The second finite difference of the profile counts exponents exactly equal to `k`. -/
theorem primaryExactRankOfExponents_eq_exponentCountEq (exps : List ℕ) {k : ℕ}
    (hk : 0 < k) :
    primaryExactRankOfExponents exps k = exponentCountEq exps k := by
  rw [primaryExactRankOfExponents, primaryRankAtLeastOfExponents_eq_exponentCountAtLeast exps hk,
    primaryRankAtLeastOfExponents_eq_exponentCountAtLeast exps (Nat.succ_pos k),
    exponentCountAtLeast_sub_succ_eq_exponentCountEq]

/-- Reconstructing from an abstract profile uses exact exponent multiplicities. -/
theorem primaryPowersOfExponentProfile_eq_countEq (p bound : ℕ) (exps : List ℕ) :
    primaryPowersOfExponentProfile p bound exps =
      (positiveIndices bound).flatMap fun k => List.replicate (exponentCountEq exps k) (p ^ k) := by
  unfold primaryPowersOfExponentProfile
  apply List.flatMap_congr
  intro k hk
  rw [primaryExactRankOfExponents_eq_exponentCountEq]
  unfold positiveIndices at hk
  simp only [List.mem_map, List.mem_range] at hk
  rcases hk with ⟨j, _, rfl⟩
  exact Nat.succ_pos j

end FiniteAbelianSmith
