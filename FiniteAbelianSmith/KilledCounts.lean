/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frankie Wang
-/

import FiniteAbelianSmith.MulTable

/-!
# Killed-Element Counts

This file contains the killed-by-`p ^ k` counts used by the finite abelian table
classifier.

## Main definitions

* `tableKilledByPrimePowerCount`: number of listed elements killed by `p ^ k`.
* `tableKilledPrimeLog`: prime-factor multiplicity of the killed count.
* `tablePrimaryRankAtLeast`: finite-difference ranks used to recover primary
  cyclic powers.
-/

namespace FiniteAbelianSmith

/-- Positive indices `[1, ..., n]`. -/
def positiveIndices (n : ℕ) : List ℕ :=
  (List.range n).map Nat.succ

/-- Recurrence for `positiveIndices`. -/
theorem positiveIndices_succ (n : ℕ) :
    positiveIndices (n + 1) = positiveIndices n ++ [n + 1] := by
  simp [positiveIndices, List.range_succ]

/-- Members of `positiveIndices n` are at most `n`. -/
theorem mem_positiveIndices_le {k n : ℕ} (hk : k ∈ positiveIndices n) :
    k ≤ n := by
  unfold positiveIndices at hk
  simp only [List.mem_map, List.mem_range] at hk
  rcases hk with ⟨j, hj, rfl⟩
  exact Nat.succ_le_of_lt hj

/-- Distinct prime factors of `n`, in the order produced by mathlib's factor
list. -/
def distinctPrimeFactors (n : ℕ) : List ℕ :=
  (Nat.primeFactorsList n).eraseDups

/-- Members of `distinctPrimeFactors n` are prime. -/
theorem prime_of_mem_distinctPrimeFactors {n p : ℕ}
    (hp : p ∈ distinctPrimeFactors n) : Nat.Prime p :=
  Nat.prime_of_mem_primeFactorsList (by simpa [distinctPrimeFactors] using hp)

/-- The exponent of `p` in the prime factorisation of `n`. -/
def primeMultiplicity (p n : ℕ) : ℕ :=
  (Nat.primeFactorsList n).count p

/-- Count listed elements killed by the table power `p ^ k`. -/
def tableKilledByPrimePowerCount {α : Type*} [DecidableEq α] (elems : List α)
    (one : α) (mul : α → α → α) (p k : ℕ) : ℕ :=
  (elems.filter fun x => decide (tablePow mul one x (p ^ k) = one)).length

/-- Prime-factor multiplicity of the killed-by-`p ^ k` count. -/
def tableKilledPrimeLog {α : Type*} [DecidableEq α] (elems : List α)
    (one : α) (mul : α → α → α) (p k : ℕ) : ℕ :=
  primeMultiplicity p (tableKilledByPrimePowerCount elems one mul p k)

/-- Difference of consecutive killed-count logs, interpreted as the number of
primary factors with exponent at least `k` on valid finite abelian tables. -/
def tablePrimaryRankAtLeast {α : Type*} [DecidableEq α] (elems : List α)
    (one : α) (mul : α → α → α) (p k : ℕ) : ℕ :=
  tableKilledPrimeLog elems one mul p k - tableKilledPrimeLog elems one mul p (k - 1)

end FiniteAbelianSmith
