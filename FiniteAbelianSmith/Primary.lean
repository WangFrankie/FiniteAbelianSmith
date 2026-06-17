/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frankie Wang
-/

import FiniteAbelianSmith.PrimaryProfile

/-!
# Primary Components

This file reconstructs primary elementary divisors from killed-count data.
-/

namespace FiniteAbelianSmith

private theorem mem_flatMap_replicate_pow_dvd_last {p : ℕ} {count : ℕ → ℕ} {n x : ℕ}
    (hx : x ∈ (positiveIndices n).flatMap fun k => List.replicate (count k) (p ^ k)) :
    x ∣ p ^ n := by
  simp only [List.mem_flatMap] at hx
  rcases hx with ⟨k, hk, hx⟩
  have hx_eq : x = p ^ k := by
    simpa using List.eq_of_mem_replicate hx
  rw [hx_eq]
  exact Nat.pow_dvd_pow p (mem_positiveIndices_le hk)

private theorem flatMap_replicate_pow_isChain_dvd (p : ℕ) (count : ℕ → ℕ) :
    ∀ n : ℕ,
      List.IsChain (fun n m : ℕ => n ∣ m)
        ((positiveIndices n).flatMap fun k => List.replicate (count k) (p ^ k))
  | 0 => by simp [positiveIndices]
  | n + 1 => by
      rw [positiveIndices_succ, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (flatMap_replicate_pow_isChain_dvd p count n).append
        (List.isChain_replicate_of_rel (count (n + 1)) (dvd_refl (p ^ (n + 1)))) ?_
      intro x hx y hy
      have hxmem :
          x ∈ (positiveIndices n).flatMap fun k => List.replicate (count k) (p ^ k) := by
        have hxsome :
            ((positiveIndices n).flatMap fun k => List.replicate (count k) (p ^ k)).getLast? =
              some x := by
          exact Option.mem_def.mp hx
        rcases List.getLast?_eq_some_iff.mp hxsome with ⟨zs, hzs⟩
        rw [hzs]
        simp
      have hy_eq : y = p ^ (n + 1) := by
        have hysome : (List.replicate (count (n + 1)) (p ^ (n + 1))).head? =
            some y := by
          exact Option.mem_def.mp hy
        cases hc : count (n + 1) with
        | zero => simp [hc] at hysome
        | succ _ => exact Eq.symm (by simpa [List.head?_replicate, hc] using hysome)
      rw [hy_eq]
      exact (mem_flatMap_replicate_pow_dvd_last hxmem).trans
        (Nat.pow_dvd_pow p (Nat.le_succ n))

/-- The `p`-primary cyclic factors, in elementary-divisor form, read from a
finite abelian multiplication table.

For a finite abelian `p`-group with cyclic factors `p ^ λᵢ`, the number of
elements killed by `p ^ k` is `p ^ (Σ i, min k λᵢ)`.  Taking the `p`-adic
valuation of those counts and then finite differences recovers the number of
factors with each exact exponent. -/
def primaryInvariantPowersOfMulTable {α : Type*} [DecidableEq α] (elems : List α)
    (one : α) (mul : α → α → α) (p : ℕ) : List ℕ :=
  let exponentBound := primeMultiplicity p elems.length
  (positiveIndices exponentBound).flatMap fun k =>
    List.replicate
      (tablePrimaryRankAtLeast elems one mul p k -
        tablePrimaryRankAtLeast elems one mul p (k + 1))
      (p ^ k)

/-- If a table has the primary killed-count profile attached to a list of
exponents, then the table-level primary reconstruction is the abstract profile
reconstruction from those exponents. -/
theorem primaryInvariantPowersOfMulTable_eq_primaryPowersOfExponentProfile_of_rankAtLeast
    {α : Type*} [DecidableEq α] {elems : List α} {one : α} {mul : α → α → α}
    {p : ℕ} {exps : List ℕ}
    (hrank : ∀ k,
      tablePrimaryRankAtLeast elems one mul p k = primaryRankAtLeastOfExponents exps k) :
    primaryInvariantPowersOfMulTable elems one mul p =
      primaryPowersOfExponentProfile p (primeMultiplicity p elems.length) exps := by
  unfold primaryInvariantPowersOfMulTable primaryPowersOfExponentProfile
  apply List.flatMap_congr
  intro k _
  simp [primaryExactRankOfExponents, hrank]

/-- If a table has the primary killed-count profile attached to a list of
exponents, then the executable primary reconstruction repeats each `p ^ k` by
the number of exponents exactly equal to `k`. -/
theorem primaryInvariantPowersOfMulTable_eq_countEq_of_rankAtLeast
    {α : Type*} [DecidableEq α] {elems : List α} {one : α} {mul : α → α → α}
    {p : ℕ} {exps : List ℕ}
    (hrank : ∀ k,
      tablePrimaryRankAtLeast elems one mul p k = primaryRankAtLeastOfExponents exps k) :
    primaryInvariantPowersOfMulTable elems one mul p =
      (positiveIndices (primeMultiplicity p elems.length)).flatMap fun k =>
        List.replicate (exponentCountEq exps k) (p ^ k) := by
  rw [primaryInvariantPowersOfMulTable_eq_primaryPowersOfExponentProfile_of_rankAtLeast hrank,
    primaryPowersOfExponentProfile_eq_countEq]

/-- The primary elementary divisors recovered for a positive `p` are positive. -/
theorem primaryInvariantPowersOfMulTable_positive {α : Type*} [DecidableEq α]
    {elems : List α} {one : α} {mul : α → α → α} {p : ℕ} (hp : 0 < p) :
    ∀ n ∈ primaryInvariantPowersOfMulTable elems one mul p, 0 < n := by
  intro n hn
  unfold primaryInvariantPowersOfMulTable at hn
  simp only [List.mem_flatMap] at hn
  rcases hn with ⟨k, hk, hn⟩
  have hn_eq : n = p ^ k := by
    simpa using List.eq_of_mem_replicate hn
  rw [hn_eq]
  exact pow_pos hp k

/-- The primary elementary divisors recovered for one prime form a divisibility
chain. -/
theorem primaryInvariantPowersOfMulTable_isChain_dvd {α : Type*} [DecidableEq α]
    (elems : List α) (one : α) (mul : α → α → α) (p : ℕ) :
    List.IsChain (fun n m : ℕ => n ∣ m) (primaryInvariantPowersOfMulTable elems one mul p) := by
  unfold primaryInvariantPowersOfMulTable
  exact flatMap_replicate_pow_isChain_dvd p
    (fun k =>
      tablePrimaryRankAtLeast elems one mul p k -
        tablePrimaryRankAtLeast elems one mul p (k + 1))
    (primeMultiplicity p elems.length)

end FiniteAbelianSmith
