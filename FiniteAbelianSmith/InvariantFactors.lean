/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frankie Wang
-/

import FiniteAbelianSmith.Primary

/-!
# Invariant Factors

This file assembles primary elementary divisors into invariant factors and
provides executable finite-table classifier facades.
-/

namespace FiniteAbelianSmith

private def leftPadWithOnes (width : ℕ) (xs : List ℕ) : List ℕ :=
  List.replicate (width - xs.length) 1 ++ xs

private def maxListLength (xss : List (List ℕ)) : ℕ :=
  xss.foldl (fun width xs => max width xs.length) 0

private theorem leftPadWithOnes_positive {width : ℕ} {xs : List ℕ}
    (hpos : ∀ n ∈ xs, 0 < n) :
    ∀ n ∈ leftPadWithOnes width xs, 0 < n := by
  intro n hn
  rw [leftPadWithOnes, List.mem_append] at hn
  rcases hn with hn | hn
  · have hn_one : n = 1 := by
      simpa using List.eq_of_mem_replicate hn
    omega
  · exact hpos n hn

private theorem zipWith_mul_positive :
    ∀ {xs ys : List ℕ}, (∀ n ∈ xs, 0 < n) → (∀ n ∈ ys, 0 < n) →
      ∀ n ∈ List.zipWith (fun m n => m * n) xs ys, 0 < n
  | [], _, _, _, n, hn => by cases hn
  | _ :: _, [], _, _, n, hn => by cases hn
  | x :: xs, y :: ys, hx, hy, n, hn => by
      simp only [List.zipWith_cons_cons, List.mem_cons] at hn
      rcases hn with rfl | hn
      · exact Nat.mul_pos (hx x (by simp)) (hy y (by simp))
      · exact zipWith_mul_positive
          (fun n hn => hx n (List.mem_cons_of_mem x hn))
          (fun n hn => hy n (List.mem_cons_of_mem y hn)) n hn

private theorem foldl_zipWith_leftPadWithOnes_positive (width : ℕ) :
    ∀ (components : List (List ℕ)) (acc : List ℕ),
      (∀ n ∈ acc, 0 < n) →
        (∀ xs ∈ components, ∀ n ∈ xs, 0 < n) →
          ∀ n ∈ components.foldl
            (fun acc xs => List.zipWith (fun m n => m * n) acc (leftPadWithOnes width xs))
            acc,
            0 < n
  | [], acc, hacc, _, n, hn => hacc n hn
  | xs :: components, acc, hacc, hcomponents, n, hn => by
      exact foldl_zipWith_leftPadWithOnes_positive width components
        (List.zipWith (fun m n => m * n) acc (leftPadWithOnes width xs))
        (zipWith_mul_positive hacc
          (leftPadWithOnes_positive (hcomponents xs (by simp))))
        (fun ys hys => hcomponents ys (List.mem_cons_of_mem xs hys)) n hn

private theorem leftPadWithOnes_isChain_dvd {width : ℕ} {xs : List ℕ}
    (hchain : List.IsChain (fun n m : ℕ => n ∣ m) xs) :
    List.IsChain (fun n m : ℕ => n ∣ m) (leftPadWithOnes width xs) := by
  rw [leftPadWithOnes]
  refine (List.isChain_replicate_of_rel (width - xs.length) (dvd_refl 1)).append hchain ?_
  intro x hx y _
  have hx_one : x = 1 := by
    cases hk : width - xs.length with
    | zero => simp [hk] at hx
    | succ _ => exact Eq.symm (by simpa [List.getLast?_replicate, hk] using hx)
  rw [hx_one]
  exact one_dvd y

private theorem zipWith_mul_isChain_dvd :
    ∀ {xs ys : List ℕ}, List.IsChain (fun n m : ℕ => n ∣ m) xs →
      List.IsChain (fun n m : ℕ => n ∣ m) ys →
        List.IsChain (fun n m : ℕ => n ∣ m) (List.zipWith (fun m n => m * n) xs ys)
  | [], _, _, _ => List.IsChain.nil
  | _ :: _, [], _, _ => List.IsChain.nil
  | [_], _ :: [], _, _ => List.IsChain.singleton _
  | [_], _ :: _ :: _, _, _ => List.IsChain.singleton _
  | _ :: _ :: _, [_], _, _ => List.IsChain.singleton _
  | _ :: _ :: xs, _ :: _ :: ys, hx, hy => by
      cases hx with
      | cons_cons hx12 hxs =>
          cases hy with
          | cons_cons hy12 hys =>
              exact List.IsChain.cons_cons (mul_dvd_mul hx12 hy12)
                (zipWith_mul_isChain_dvd hxs hys)

private theorem foldl_zipWith_leftPadWithOnes_isChain_dvd (width : ℕ) :
    ∀ (components : List (List ℕ)) (acc : List ℕ),
      List.IsChain (fun n m : ℕ => n ∣ m) acc →
        (∀ xs ∈ components, List.IsChain (fun n m : ℕ => n ∣ m) xs) →
          List.IsChain (fun n m : ℕ => n ∣ m)
            (components.foldl
              (fun acc xs => List.zipWith (fun m n => m * n) acc (leftPadWithOnes width xs))
              acc)
  | [], acc, hacc, _ => hacc
  | xs :: components, acc, hacc, hcomponents => by
      exact foldl_zipWith_leftPadWithOnes_isChain_dvd width components
        (List.zipWith (fun m n => m * n) acc (leftPadWithOnes width xs))
        (zipWith_mul_isChain_dvd hacc
          (leftPadWithOnes_isChain_dvd (hcomponents xs (by simp))))
        (fun ys hys => hcomponents ys (List.mem_cons_of_mem xs hys))

/-- The unfiltered columnwise product used to combine elementary divisors into
invariant factors.  Entries equal to `1` are removed by
`invariantFactorsOfPrimaryComponents`. -/
def invariantFactorsOfPrimaryComponentsRaw (components : List (List ℕ)) : List ℕ :=
  let width := maxListLength components
  components.foldl
    (fun acc xs => List.zipWith (fun m n => m * n) acc (leftPadWithOnes width xs))
    (List.replicate width 1)

/-- Positive primary-component entries give positive raw columnwise products. -/
theorem invariantFactorsOfPrimaryComponentsRaw_positive_of_components_positive
    {components : List (List ℕ)}
    (hcomponents : ∀ xs ∈ components, ∀ n ∈ xs, 0 < n) :
    ∀ n ∈ invariantFactorsOfPrimaryComponentsRaw components, 0 < n := by
  rw [invariantFactorsOfPrimaryComponentsRaw]
  exact foldl_zipWith_leftPadWithOnes_positive (maxListLength components) components
    (List.replicate (maxListLength components) 1)
    (by
      intro n hn
      have hn_one : n = 1 := by
        simpa using List.eq_of_mem_replicate hn
      omega)
    hcomponents

/-- If every primary component is a divisibility chain, then the raw columnwise
product is a divisibility chain. -/
theorem invariantFactorsOfPrimaryComponentsRaw_isChain_dvd_of_components_isChain
    {components : List (List ℕ)}
    (hcomponents : ∀ xs ∈ components, List.IsChain (fun n m : ℕ => n ∣ m) xs) :
    List.IsChain (fun n m : ℕ => n ∣ m)
      (invariantFactorsOfPrimaryComponentsRaw components) := by
  rw [invariantFactorsOfPrimaryComponentsRaw]
  exact foldl_zipWith_leftPadWithOnes_isChain_dvd (maxListLength components) components
    (List.replicate (maxListLength components) 1)
    (List.isChain_replicate_of_rel (maxListLength components) (dvd_refl 1))
    hcomponents

/-- Combine per-prime elementary divisors into invariant factors.

Each prime-primary list is padded on the left with `1`s and the columns are
multiplied.  This is the standard conversion from elementary divisors to
invariant factors. -/
def invariantFactorsOfPrimaryComponents (components : List (List ℕ)) : List ℕ :=
  (invariantFactorsOfPrimaryComponentsRaw components).filter fun n => decide (n ≠ 1)

/-- The primary-component combiner returns an executable invariant-factor list
once its raw columnwise product is known to be a positive divisibility chain. -/
theorem invariantFactorsOfPrimaryComponents_isInvariantFactorList_of_raw_positive_isChain
    {components : List (List ℕ)}
    (hpos : ∀ n ∈ invariantFactorsOfPrimaryComponentsRaw components, 0 < n)
    (hchain : List.IsChain (fun n m : ℕ => n ∣ m)
      (invariantFactorsOfPrimaryComponentsRaw components)) :
    isInvariantFactorList (invariantFactorsOfPrimaryComponents components) = true := by
  simpa [invariantFactorsOfPrimaryComponents] using
    isInvariantFactorList_filter_ne_one_of_positive_isChain hpos hchain

/-- The primary-component combiner returns an executable invariant-factor list
once all component entries are positive and the raw columnwise product is a
divisibility chain. -/
theorem invariantFactorsOfPrimaryComponents_isInvariantFactorList_of_components_positive_isChain
    {components : List (List ℕ)}
    (hcomponents : ∀ xs ∈ components, ∀ n ∈ xs, 0 < n)
    (hchain : List.IsChain (fun n m : ℕ => n ∣ m)
      (invariantFactorsOfPrimaryComponentsRaw components)) :
    isInvariantFactorList (invariantFactorsOfPrimaryComponents components) = true :=
  invariantFactorsOfPrimaryComponents_isInvariantFactorList_of_raw_positive_isChain
    (invariantFactorsOfPrimaryComponentsRaw_positive_of_components_positive hcomponents) hchain

/-- The primary-component combiner returns an executable invariant-factor list
once all component entries are positive and every component is a divisibility
chain. -/
theorem invariantFactorsOfPrimaryComponents_isInvariantFactorList_of_components_positive_chains
    {components : List (List ℕ)}
    (hpositive : ∀ xs ∈ components, ∀ n ∈ xs, 0 < n)
    (hchains : ∀ xs ∈ components, List.IsChain (fun n m : ℕ => n ∣ m) xs) :
    isInvariantFactorList (invariantFactorsOfPrimaryComponents components) = true :=
  invariantFactorsOfPrimaryComponents_isInvariantFactorList_of_components_positive_isChain
    hpositive (invariantFactorsOfPrimaryComponentsRaw_isChain_dvd_of_components_isChain hchains)

/-- Compute invariant factors directly from a finite abelian multiplication
table.

This is the table-level analogue of a Smith normal form computation: for each
prime divisor of the table cardinality, recover the primary elementary divisors
from killed-by-`p ^ k` counts, then combine the primary data into invariant
factors.  On valid finite abelian group tables, the returned list is the
standard invariant-factor description. -/
def invariantFactorsOfMulTable {α : Type*} [DecidableEq α] (elems : List α)
    (one : α) (mul : α → α → α) : List ℕ :=
  invariantFactorsOfPrimaryComponents
    ((distinctPrimeFactors elems.length).map fun p =>
      primaryInvariantPowersOfMulTable elems one mul p)

/-- The raw table classifier always returns factors in executable
invariant-factor normal form. -/
theorem invariantFactorsOfMulTable_isInvariantFactorList {α : Type*} [DecidableEq α]
    (elems : List α) (one : α) (mul : α → α → α) :
    isInvariantFactorList (invariantFactorsOfMulTable elems one mul) = true := by
  unfold invariantFactorsOfMulTable
  apply invariantFactorsOfPrimaryComponents_isInvariantFactorList_of_components_positive_chains
  · intro xs hxs n hn
    simp only [List.mem_map] at hxs
    rcases hxs with ⟨p, hp, rfl⟩
    exact primaryInvariantPowersOfMulTable_positive
      (prime_of_mem_distinctPrimeFactors hp).pos n hn
  · intro xs hxs
    simp only [List.mem_map] at hxs
    rcases hxs with ⟨p, _, rfl⟩
    exact primaryInvariantPowersOfMulTable_isChain_dvd elems one mul p

/-- Compute invariant factors from a multiplication table, then search for
source-table generators that realize the corresponding standard target. -/
def tableStandardIsoSearchResult? {α : Type*} [DecidableEq α] (sourceElems : List α)
    (one : α) (mul : α → α → α) : Option (TableStandardIsoSearchResult α) :=
  let ns := invariantFactorsOfMulTable sourceElems one mul
  match tableFindStandardGenerators? sourceElems mul one ns with
  | some generators => some { factors := ns, generators }
  | none => none

namespace TableStandardIsoSearchResult

/-- If the table-level standard-isomorphism search returns `result`, then the
stored factors are exactly the invariant factors computed from the table. -/
theorem factors_eq_invariantFactorsOfMulTable_of_search_eq {α : Type*} [DecidableEq α]
    {sourceElems : List α} {one : α} {mul : α → α → α}
    {result : TableStandardIsoSearchResult α}
    (h : tableStandardIsoSearchResult? sourceElems one mul = some result) :
    result.factors = invariantFactorsOfMulTable sourceElems one mul := by
  unfold tableStandardIsoSearchResult? at h
  cases hgens : tableFindStandardGenerators? sourceElems mul one
      (invariantFactorsOfMulTable sourceElems one mul) with
  | none =>
      simp only [hgens] at h
      cases h
  | some generators =>
      simp only [hgens, Option.some.injEq] at h
      cases h
      rfl

end TableStandardIsoSearchResult

/-- Check whether the full table-level standard-isomorphism search succeeds. -/
def tableStandardIsoSearchSucceeds {α : Type*} [DecidableEq α] (sourceElems : List α)
    (one : α) (mul : α → α → α) : Bool :=
  match tableStandardIsoSearchResult? sourceElems one mul with
  | some result => result.verifies sourceElems mul one
  | none => false

/-- If the executable standard-isomorphism search succeeds, then it has a
concrete verified search result whose factors are the raw table factors. -/
theorem exists_tableStandardIsoSearchResult?_eq_some_of_searchSucceeds
    {α : Type*} [DecidableEq α] {sourceElems : List α} {one : α} {mul : α → α → α}
    (hsuccess : tableStandardIsoSearchSucceeds sourceElems one mul = true) :
    ∃ result, tableStandardIsoSearchResult? sourceElems one mul = some result ∧
      result.verifies sourceElems mul one = true ∧
        result.factors = invariantFactorsOfMulTable sourceElems one mul := by
  unfold tableStandardIsoSearchSucceeds at hsuccess
  cases hsearch : tableStandardIsoSearchResult? sourceElems one mul with
  | none =>
      simp [hsearch] at hsuccess
  | some result =>
      have hverify : result.verifies sourceElems mul one = true := by
        simpa [tableStandardIsoSearchSucceeds, hsearch] using hsuccess
      exact ⟨result, rfl, hverify,
        result.factors_eq_invariantFactorsOfMulTable_of_search_eq hsearch⟩

/-- If the raw invariant-factor target has a valid generator tuple in the finite
search space, then the table-level standard-isomorphism search returns a
verified result. -/
theorem exists_tableStandardIsoSearchResult?_eq_some_of_generatorTuple
    {α : Type*} [DecidableEq α] {sourceElems : List α} {one : α} {mul : α → α → α}
    {gens : List α}
    (hmem : gens ∈ tableGeneratorTuples sourceElems
      (invariantFactorsOfMulTable sourceElems one mul).length)
    (hgens : tableGeneratorsDefineStandardMulEquiv sourceElems mul one
      (invariantFactorsOfMulTable sourceElems one mul) gens = true) :
    ∃ result, tableStandardIsoSearchResult? sourceElems one mul = some result ∧
      result.factors = invariantFactorsOfMulTable sourceElems one mul ∧
        result.verifies sourceElems mul one = true := by
  obtain ⟨found, hfind, hfound⟩ :=
    exists_tableFindStandardGenerators?_eq_some_of_mem hmem hgens
  refine ⟨{ factors := invariantFactorsOfMulTable sourceElems one mul, generators := found },
    ?_, rfl, ?_⟩
  · simp [tableStandardIsoSearchResult?, hfind]
  · exact hfound

/-- If the raw invariant-factor target has a valid generator tuple in the finite
search space, then the executable standard-isomorphism search succeeds. -/
theorem tableStandardIsoSearchSucceeds_of_generatorTuple
    {α : Type*} [DecidableEq α] {sourceElems : List α} {one : α} {mul : α → α → α}
    {gens : List α}
    (hmem : gens ∈ tableGeneratorTuples sourceElems
      (invariantFactorsOfMulTable sourceElems one mul).length)
    (hgens : tableGeneratorsDefineStandardMulEquiv sourceElems mul one
      (invariantFactorsOfMulTable sourceElems one mul) gens = true) :
    tableStandardIsoSearchSucceeds sourceElems one mul = true := by
  obtain ⟨result, hsearch, _hfactors, hverify⟩ :=
    exists_tableStandardIsoSearchResult?_eq_some_of_generatorTuple hmem hgens
  simp [tableStandardIsoSearchSucceeds, hsearch, hverify]

/-- Search directly for a standard-isomorphism result whose executable
certificate data checks pass.

This avoids depending on the first merely verified generator tuple: the
certified search ranges over the same finite tuple space, but filters by the
full certificate boundary used to construct a bundled multiplicative
equivalence. -/
def tableCertifiedStandardIsoSearchResult? {α : Type*} [DecidableEq α]
    (sourceElems : List α) (one : α) (mul : α → α → α) :
    Option (TableStandardIsoSearchResult α) :=
  let ns := invariantFactorsOfMulTable sourceElems one mul
  match (tableGeneratorTuples sourceElems ns.length).find? fun generators =>
    ({ factors := ns, generators } : TableStandardIsoSearchResult α).certificateDataChecks
      sourceElems mul one with
  | some generators => some { factors := ns, generators }
  | none => none

/-- A result returned by the certificate-aware search has passing executable
certificate data checks. -/
theorem certificateDataChecks_of_tableCertifiedStandardIsoSearchResult?_eq_some
    {α : Type*} [DecidableEq α] {sourceElems : List α} {one : α} {mul : α → α → α}
    {result : TableStandardIsoSearchResult α}
    (h : tableCertifiedStandardIsoSearchResult? sourceElems one mul = some result) :
    result.certificateDataChecks sourceElems mul one = true := by
  unfold tableCertifiedStandardIsoSearchResult? at h
  cases hfind : (tableGeneratorTuples sourceElems
      (invariantFactorsOfMulTable sourceElems one mul).length).find? fun generators =>
        ({ factors := invariantFactorsOfMulTable sourceElems one mul, generators } :
          TableStandardIsoSearchResult α).certificateDataChecks sourceElems mul one with
  | none =>
      simp [hfind] at h
  | some generators =>
      have hcheck :=
        true_of_find?_eq_some
          (fun generators =>
            ({ factors := invariantFactorsOfMulTable sourceElems one mul, generators } :
              TableStandardIsoSearchResult α).certificateDataChecks sourceElems mul one)
          hfind
      have hresult :
          ({ factors := invariantFactorsOfMulTable sourceElems one mul, generators } :
            TableStandardIsoSearchResult α) = result := by
        simpa only [hfind, Option.some.injEq] using h
      cases hresult
      exact hcheck

/-- A result returned by the certificate-aware search stores exactly the raw
invariant factors computed from the same multiplication table. -/
theorem factors_eq_invariantFactorsOfMulTable_of_tableCertifiedStandardIsoSearchResult?_eq_some
    {α : Type*} [DecidableEq α] {sourceElems : List α} {one : α} {mul : α → α → α}
    {result : TableStandardIsoSearchResult α}
    (h : tableCertifiedStandardIsoSearchResult? sourceElems one mul = some result) :
    result.factors = invariantFactorsOfMulTable sourceElems one mul := by
  unfold tableCertifiedStandardIsoSearchResult? at h
  cases hfind : (tableGeneratorTuples sourceElems
      (invariantFactorsOfMulTable sourceElems one mul).length).find? fun generators =>
        ({ factors := invariantFactorsOfMulTable sourceElems one mul, generators } :
          TableStandardIsoSearchResult α).certificateDataChecks sourceElems mul one with
  | none =>
      simp [hfind] at h
  | some generators =>
      have hresult :
          ({ factors := invariantFactorsOfMulTable sourceElems one mul, generators } :
            TableStandardIsoSearchResult α) = result := by
        simpa only [hfind, Option.some.injEq] using h
      cases hresult
      rfl

/-- A result returned by the certificate-aware search still verifies as a
table-level standard equivalence. -/
theorem verifies_of_tableCertifiedStandardIsoSearchResult?_eq_some
    {α : Type*} [DecidableEq α] {sourceElems : List α} {one : α} {mul : α → α → α}
    {result : TableStandardIsoSearchResult α}
    (h : tableCertifiedStandardIsoSearchResult? sourceElems one mul = some result) :
    result.verifies sourceElems mul one = true :=
  result.verifies_of_certificateDataChecks
    (certificateDataChecks_of_tableCertifiedStandardIsoSearchResult?_eq_some h)

/-- Certificate-aware search success implies success of the table-level
verified generator search. -/
theorem tableStandardIsoSearchSucceeds_of_tableCertifiedStandardIsoSearchResult?_eq_some
    {α : Type*} [DecidableEq α] {sourceElems : List α} {one : α} {mul : α → α → α}
    {result : TableStandardIsoSearchResult α}
    (h : tableCertifiedStandardIsoSearchResult? sourceElems one mul = some result) :
    tableStandardIsoSearchSucceeds sourceElems one mul = true := by
  unfold tableCertifiedStandardIsoSearchResult? at h
  cases hfind : (tableGeneratorTuples sourceElems
      (invariantFactorsOfMulTable sourceElems one mul).length).find? fun generators =>
        ({ factors := invariantFactorsOfMulTable sourceElems one mul, generators } :
          TableStandardIsoSearchResult α).certificateDataChecks sourceElems mul one with
  | none =>
      simp [hfind] at h
  | some generators =>
      have hmem :
          generators ∈ tableGeneratorTuples sourceElems
            (invariantFactorsOfMulTable sourceElems one mul).length :=
        mem_of_find?_eq_some hfind
      have hcheck :=
        true_of_find?_eq_some
          (fun generators =>
            ({ factors := invariantFactorsOfMulTable sourceElems one mul, generators } :
              TableStandardIsoSearchResult α).certificateDataChecks sourceElems mul one)
          hfind
      have hgens :
          tableGeneratorsDefineStandardMulEquiv sourceElems mul one
              (invariantFactorsOfMulTable sourceElems one mul) generators = true := by
        exact
          ({ factors := invariantFactorsOfMulTable sourceElems one mul, generators } :
            TableStandardIsoSearchResult α).verifies_of_certificateDataChecks hcheck
      exact tableStandardIsoSearchSucceeds_of_generatorTuple hmem hgens

/-- If a complete certificate-data candidate is present in the finite generator
search space, then the certificate-aware standard-isomorphism search returns a
certified result with the raw invariant factors. -/
theorem exists_tableCertifiedStandardIsoSearchResult?_eq_some_of_certificateDataChecks
    {α : Type*} [DecidableEq α] {sourceElems : List α} {one : α} {mul : α → α → α}
    {gens : List α}
    (hmem : gens ∈ tableGeneratorTuples sourceElems
      (invariantFactorsOfMulTable sourceElems one mul).length)
    (hcheck :
      ({ factors := invariantFactorsOfMulTable sourceElems one mul, generators := gens } :
        TableStandardIsoSearchResult α).certificateDataChecks sourceElems mul one = true) :
    ∃ result, tableCertifiedStandardIsoSearchResult? sourceElems one mul = some result ∧
      result.certificateDataChecks sourceElems mul one = true ∧
        result.factors = invariantFactorsOfMulTable sourceElems one mul := by
  obtain ⟨found, hfind, hfoundCheck⟩ :=
    exists_find?_eq_some_of_exists_mem_eq_true
      (fun generators =>
        ({ factors := invariantFactorsOfMulTable sourceElems one mul, generators } :
          TableStandardIsoSearchResult α).certificateDataChecks sourceElems mul one)
      ⟨gens, hmem, hcheck⟩
  refine ⟨{ factors := invariantFactorsOfMulTable sourceElems one mul, generators := found },
    ?_, ?_, rfl⟩
  · simp [tableCertifiedStandardIsoSearchResult?, hfind]
  · exact hfoundCheck

/-- Compute the standard finite-abelian-group isomorphism type directly from a
multiplication table. -/
def standardIsoTypeOfMulTable {α : Type*} [DecidableEq α] (elems : List α)
    (one : α) (mul : α → α → α) : StandardGroupIsoType :=
  if elems.length = 0 then
    StandardGroupIsoType.unknown 0
  else
    StandardGroupIsoType.product (invariantFactorsOfMulTable elems one mul)

/-- On a nonempty table, the raw classifier returns a product whose factors are
in executable invariant-factor normal form. -/
theorem standardIsoTypeOfMulTable_exists_product_isInvariantFactorList
    {α : Type*} [DecidableEq α] {elems : List α} {one : α} {mul : α → α → α}
    (hne : elems.length ≠ 0) :
    ∃ ns, standardIsoTypeOfMulTable elems one mul = StandardGroupIsoType.product ns ∧
      isInvariantFactorList ns = true := by
  refine ⟨invariantFactorsOfMulTable elems one mul, ?_, ?_⟩
  · simp [standardIsoTypeOfMulTable, hne]
  · exact invariantFactorsOfMulTable_isInvariantFactorList elems one mul

/-- Compute a standard isomorphism type only when the certificate-aware generator
search succeeds. -/
def certifiedStandardIsoTypeOfMulTable? {α : Type*} [DecidableEq α] (sourceElems : List α)
    (one : α) (mul : α → α → α) : Option StandardGroupIsoType :=
  if sourceElems.length = 0 then
    none
  else
    match tableCertifiedStandardIsoSearchResult? sourceElems one mul with
    | some result => some (StandardGroupIsoType.product result.factors)
    | none => none

/-- If a complete certificate-data candidate is present in the finite generator
search space of a nonempty table, then the certified executable facade returns
the raw invariant-factor product. -/
theorem certifiedStandardIsoTypeOfMulTable?_eq_some_of_certificateDataChecks
    {α : Type*} [DecidableEq α] {sourceElems : List α} {one : α} {mul : α → α → α}
    {gens : List α}
    (hne : sourceElems.length ≠ 0)
    (hmem : gens ∈ tableGeneratorTuples sourceElems
      (invariantFactorsOfMulTable sourceElems one mul).length)
    (hcheck :
      ({ factors := invariantFactorsOfMulTable sourceElems one mul, generators := gens } :
        TableStandardIsoSearchResult α).certificateDataChecks sourceElems mul one = true) :
    certifiedStandardIsoTypeOfMulTable? sourceElems one mul =
      some (StandardGroupIsoType.product (invariantFactorsOfMulTable sourceElems one mul)) := by
  obtain ⟨result, hsearch, _hcheck, hfactors⟩ :=
    exists_tableCertifiedStandardIsoSearchResult?_eq_some_of_certificateDataChecks hmem hcheck
  simp [certifiedStandardIsoTypeOfMulTable?, hne, hsearch, hfactors]

/-- A nonempty successful table-level standard-isomorphism search identifies the
computed standard isomorphism type as the product of the returned factors. -/
theorem standardIsoTypeOfMulTable_eq_product_of_search_eq {α : Type*} [DecidableEq α]
    {sourceElems : List α} {one : α} {mul : α → α → α}
    {result : TableStandardIsoSearchResult α}
    (hne : sourceElems.length ≠ 0)
    (h : tableStandardIsoSearchResult? sourceElems one mul = some result) :
    standardIsoTypeOfMulTable sourceElems one mul =
      StandardGroupIsoType.product result.factors := by
  rw [standardIsoTypeOfMulTable]
  simp [hne, result.factors_eq_invariantFactorsOfMulTable_of_search_eq h]

/-- A nonempty successful executable standard-isomorphism search identifies the
raw standard type and returns a verified search result. -/
theorem exists_tableStandardIsoSearchResult?_eq_some_and_standardIsoType_eq_product
    {α : Type*} [DecidableEq α] {sourceElems : List α} {one : α} {mul : α → α → α}
    (hne : sourceElems.length ≠ 0)
    (hsuccess : tableStandardIsoSearchSucceeds sourceElems one mul = true) :
    ∃ result, tableStandardIsoSearchResult? sourceElems one mul = some result ∧
      result.verifies sourceElems mul one = true ∧
        standardIsoTypeOfMulTable sourceElems one mul =
          StandardGroupIsoType.product result.factors := by
  obtain ⟨result, hsearch, hverify, _hfactors⟩ :=
    exists_tableStandardIsoSearchResult?_eq_some_of_searchSucceeds hsuccess
  exact ⟨result, hsearch, hverify, standardIsoTypeOfMulTable_eq_product_of_search_eq hne
    hsearch⟩

/-- A nonempty successful certificate-aware table search identifies the computed
standard isomorphism type as the product of the returned factors. -/
theorem standardIsoTypeOfMulTable_eq_product_of_certified_search_eq
    {α : Type*} [DecidableEq α] {sourceElems : List α} {one : α} {mul : α → α → α}
    {result : TableStandardIsoSearchResult α}
    (hne : sourceElems.length ≠ 0)
    (h : tableCertifiedStandardIsoSearchResult? sourceElems one mul = some result) :
    standardIsoTypeOfMulTable sourceElems one mul =
      StandardGroupIsoType.product result.factors := by
  rw [standardIsoTypeOfMulTable]
  simp [hne,
    factors_eq_invariantFactorsOfMulTable_of_tableCertifiedStandardIsoSearchResult?_eq_some h]

/-- If the certified executable facade returns `product ns`, then the raw
classifier output is the same product and `ns` is in invariant-factor normal
form. -/
theorem standardIsoTypeOfMulTable_eq_product_and_isInvariantFactorList_of_certifiedStandardIsoType
    {α : Type*} [DecidableEq α]
    {sourceElems : List α} {one : α} {mul : α → α → α} {ns : List ℕ}
    (hcert : certifiedStandardIsoTypeOfMulTable? sourceElems one mul =
      some (StandardGroupIsoType.product ns)) :
    standardIsoTypeOfMulTable sourceElems one mul = StandardGroupIsoType.product ns ∧
      isInvariantFactorList ns = true := by
  unfold certifiedStandardIsoTypeOfMulTable? at hcert
  by_cases hlen : sourceElems.length = 0
  · simp only [hlen, ↓reduceIte] at hcert
    cases hcert
  · cases hsearch : tableCertifiedStandardIsoSearchResult? sourceElems one mul with
    | none =>
        simp only [hlen, ↓reduceIte, hsearch] at hcert
        cases hcert
    | some result =>
        simp only [hlen, ↓reduceIte, hsearch, Option.some.injEq,
          StandardGroupIsoType.product.injEq] at hcert
        cases hcert
        have hcheck := certificateDataChecks_of_tableCertifiedStandardIsoSearchResult?_eq_some
          hsearch
        exact ⟨standardIsoTypeOfMulTable_eq_product_of_certified_search_eq hlen hsearch,
          result.factors_isInvariantFactorList_of_certificateDataChecks hcheck⟩

/-- If the certified executable facade returns `product ns`, then it came from a
concrete table search result whose certificate data checks and whose factor list
is exactly `ns`. -/
theorem exists_search_result_of_certifiedStandardIsoTypeOfMulTable_eq_product
    {α : Type*} [DecidableEq α]
    {sourceElems : List α} {one : α} {mul : α → α → α} {ns : List ℕ}
    (hcert : certifiedStandardIsoTypeOfMulTable? sourceElems one mul =
      some (StandardGroupIsoType.product ns)) :
    ∃ result : TableStandardIsoSearchResult α,
      tableCertifiedStandardIsoSearchResult? sourceElems one mul = some result ∧
        result.certificateDataChecks sourceElems mul one = true ∧
          result.factors = ns := by
  unfold certifiedStandardIsoTypeOfMulTable? at hcert
  by_cases hlen : sourceElems.length = 0
  · simp only [hlen, ↓reduceIte] at hcert
    cases hcert
  · cases hsearch : tableCertifiedStandardIsoSearchResult? sourceElems one mul with
    | none =>
        simp only [hlen, ↓reduceIte, hsearch] at hcert
        cases hcert
    | some result =>
        simp only [hlen, ↓reduceIte, hsearch, Option.some.injEq,
          StandardGroupIsoType.product.injEq] at hcert
        exact ⟨result, rfl,
          certificateDataChecks_of_tableCertifiedStandardIsoSearchResult?_eq_some hsearch,
          hcert⟩

/-- A nonempty successful table-level search whose certificate data checks
extracts a standard type in invariant-factor normal form. -/
theorem standardIsoTypeOfMulTable_exists_product_isInvariantFactorList_of_search_eq
    {α : Type*} [DecidableEq α]
    {sourceElems : List α} {one : α} {mul : α → α → α}
    {result : TableStandardIsoSearchResult α}
    (hne : sourceElems.length ≠ 0)
    (hsearch : tableStandardIsoSearchResult? sourceElems one mul = some result)
    (hcheck : result.certificateDataChecks sourceElems mul one = true) :
    ∃ ns, standardIsoTypeOfMulTable sourceElems one mul = StandardGroupIsoType.product ns ∧
      isInvariantFactorList ns = true := by
  exact ⟨result.factors, standardIsoTypeOfMulTable_eq_product_of_search_eq hne hsearch,
    result.factors_isInvariantFactorList_of_certificateDataChecks hcheck⟩

end FiniteAbelianSmith
