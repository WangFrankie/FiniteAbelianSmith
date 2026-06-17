/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frankie Wang
-/

import FiniteAbelianSmith.InvariantFactors
import FiniteAbelianSmith.DecompositionProfile
import Mathlib.Data.Fintype.OfMap

/-!
# Correctness Boundaries for the Table Classifier

This file contains proof-carrying certificate boundaries for successful finite
abelian table classifications and states the central table-classifier theorem.

## Main definitions

* `ValidMulTable`: a finite multiplication table faithful to an ambient
  commutative group.
* `invariantFactorsOfMulTable_correct`: the intended full correctness theorem
  for the killed-count invariant-factor algorithm.
* `certifiedMulEquivOfTable`: the stable API extracting a multiplicative
  equivalence from the correctness theorem.

The proof of `invariantFactorsOfMulTable_correct` is still the remaining core
mathematical gap: it must show that the killed-count algorithm computes the
Smith/invariant-factor decomposition for every valid finite abelian table.
-/

namespace FiniteAbelianSmith

/-- Filtering a duplicate-free exhaustive list computes the cardinality of the
corresponding subtype. -/
theorem length_filter_eq_card_subtype_of_complete_nodup {α : Type*}
    [Fintype α] (xs : List α) (hcomplete : ∀ x : α, x ∈ xs) (hnodup : xs.Nodup)
    (p : α → Prop) [DecidablePred p] :
    (xs.filter fun x => decide (p x)).length = Fintype.card {x : α // p x} := by
  classical
  have hnodup_filter : (xs.filter fun x => decide (p x)).Nodup := hnodup.filter _
  have hlen : (xs.filter fun x => decide (p x)).toFinset.card =
      (xs.filter fun x => decide (p x)).length :=
    List.toFinset_card_of_nodup hnodup_filter
  have hfinset : (xs.filter fun x => decide (p x)).toFinset =
      Finset.filter p Finset.univ := by
    ext x
    simp [List.toFinset_filter, hcomplete x]
  rw [← hlen, Fintype.card_subtype p, hfinset]


/-- A finite multiplication table faithful to an ambient multiplicative type.

The table is represented by an exhaustive duplicate-free element list, a table
identity, and a table multiplication function.  The final two fields identify
the executable table data with the ambient `1` and `(*)`, so a valid table over a
`CommGroup` can be classified as a group by the generic invariant-factor
algorithm. -/
structure ValidMulTable (G : Type*) [One G] [Mul G] [DecidableEq G] where
  /-- Listed source elements of the finite table. -/
  elems : List G
  /-- Identity element used by table powers and generator reconstruction. -/
  tableOne : G
  /-- Executable table multiplication. -/
  tableMul : G → G → G
  /-- The element list covers the source type. -/
  elems_complete : ∀ x : G, x ∈ elems
  /-- The element list has no duplicate entries. -/
  elems_nodup : elems.Nodup
  /-- The table identity agrees with the ambient identity. -/
  tableOne_eq_one : tableOne = 1
  /-- The table multiplication agrees with the ambient multiplication. -/
  tableMul_eq_mul : ∀ x y, tableMul x y = x * y

namespace ValidMulTable

/-- The invariant factors computed from a valid table. -/
def invariantFactors {G : Type*} [One G] [Mul G] [DecidableEq G]
    (table : ValidMulTable G) : List ℕ :=
  invariantFactorsOfMulTable table.elems table.tableOne table.tableMul

/-- The raw standard type computed from a valid table. -/
def standardIsoType {G : Type*} [One G] [Mul G] [DecidableEq G]
    (table : ValidMulTable G) : StandardGroupIsoType :=
  standardIsoTypeOfMulTable table.elems table.tableOne table.tableMul

/-- The exhaustive element list of a valid table gives a `Fintype` instance. -/
@[reducible]
noncomputable def fintype {G : Type*} [One G] [Mul G] [DecidableEq G]
    (table : ValidMulTable G) : Fintype G :=
  Fintype.ofList table.elems table.elems_complete

/-- The exhaustive element list of a valid table makes the source type finite. -/
theorem finite {G : Type*} [One G] [Mul G] [DecidableEq G]
    (table : ValidMulTable G) : Finite G := by
  letI : Fintype G := table.fintype
  infer_instance

/-- The number of elements killed by `n`, using the table's exhaustive finite instance. -/
noncomputable def killedCard {G : Type*} [Monoid G] [DecidableEq G]
    (table : ValidMulTable G) (n : ℕ) : ℕ :=
  letI : Fintype G := table.fintype
  Fintype.card {x : G // x ^ n = 1}

end ValidMulTable

/-- A certified standard-isomorphism search result for a multiplicative type.

This packages the executable search result together with the source enumeration,
the ambient multiplication law, and the executable certificate check. -/
structure CertifiedTableStandardIsoSearchResult (G : Type*) [Mul G] [DecidableEq G] where
  /-- Listed source elements used by the table-level search. -/
  sourceElems : List G
  /-- Table multiplication used by the executable search. -/
  tableMul : G → G → G
  /-- Identity element used by table powers and generator reconstruction. -/
  one : G
  /-- The invariant factors and generators returned by the executable search. -/
  result : TableStandardIsoSearchResult G
  /-- The stored result is the actual output of `tableCertifiedStandardIsoSearchResult?`. -/
  search_eq : tableCertifiedStandardIsoSearchResult? sourceElems one tableMul = some result
  /-- The listed source elements cover the source type. -/
  source_complete : ∀ x : G, x ∈ sourceElems
  /-- The executable table multiplication agrees with the ambient multiplication. -/
  tableMul_eq_mul : ∀ x y, tableMul x y = x * y
  /-- The executable certificate data check succeeds. -/
  data_checks : result.certificateDataChecks sourceElems tableMul one = true

namespace CertifiedTableStandardIsoSearchResult

/-- Extract the result-level certificate check from the certificate-aware search. -/
theorem data_checks_of_search {G : Type*} [DecidableEq G]
    {sourceElems : List G} {tableMul : G → G → G} {one : G}
    {result : TableStandardIsoSearchResult G}
    (search_eq :
      tableCertifiedStandardIsoSearchResult? sourceElems one tableMul = some result) :
    result.certificateDataChecks sourceElems tableMul one = true :=
  certificateDataChecks_of_tableCertifiedStandardIsoSearchResult?_eq_some search_eq

/-- Build a certified search-result package from the certificate-aware
executable search result. -/
def ofSearch {G : Type*} [Mul G] [DecidableEq G]
    (sourceElems : List G) (tableMul : G → G → G) (one : G)
    (result : TableStandardIsoSearchResult G)
    (search_eq :
      tableCertifiedStandardIsoSearchResult? sourceElems one tableMul = some result)
    (source_complete : ∀ x : G, x ∈ sourceElems)
    (tableMul_eq_mul : ∀ x y, tableMul x y = x * y) :
    CertifiedTableStandardIsoSearchResult G where
  sourceElems := sourceElems
  tableMul := tableMul
  one := one
  result := result
  search_eq := search_eq
  source_complete := source_complete
  tableMul_eq_mul := tableMul_eq_mul
  data_checks := data_checks_of_search search_eq

/-- The invariant factors certified by this search result. -/
def factors {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoSearchResult G) : List ℕ :=
  cert.result.factors

/-- The certified invariant factors are exactly the factors computed from the
stored multiplication table. -/
theorem factors_eq_invariantFactorsOfMulTable {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoSearchResult G) :
    cert.factors = invariantFactorsOfMulTable cert.sourceElems cert.one cert.tableMul :=
  factors_eq_invariantFactorsOfMulTable_of_tableCertifiedStandardIsoSearchResult?_eq_some
    cert.search_eq

/-- The certified factors satisfy the executable invariant-factor normal-form
check. -/
theorem factors_isInvariantFactorList {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoSearchResult G) :
    isInvariantFactorList cert.factors = true :=
  cert.result.factors_isInvariantFactorList_of_certificateDataChecks cert.data_checks

/-- The factors computed from the stored multiplication table satisfy the
executable invariant-factor normal-form check. -/
theorem invariantFactorsOfMulTable_isInvariantFactorList {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoSearchResult G) :
    isInvariantFactorList (invariantFactorsOfMulTable cert.sourceElems cert.one cert.tableMul) =
      true := by
  rw [← cert.factors_eq_invariantFactorsOfMulTable]
  exact cert.factors_isInvariantFactorList

/-- The certified invariant factors are positive. -/
theorem factors_positive {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoSearchResult G) :
    ∀ n ∈ cert.factors, 0 < n :=
  cert.result.factors_positive_of_certificateDataChecks cert.data_checks

/-- The certified invariant factors satisfy the adjacent divisibility chain. -/
theorem factors_isChain_dvd {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoSearchResult G) :
    List.IsChain (fun n m : ℕ => n ∣ m) cert.factors :=
  cert.result.factors_isChain_dvd_of_certificateDataChecks cert.data_checks

/-- Convert a certified table search result into a standard-product certificate. -/
def toMulEquivCertificate {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoSearchResult G) :
    StandardZModProductMulEquivCertificate G cert.factors :=
  cert.result.toMulEquivCertificateOfTableMulOfCertifiedChecks cert.tableMul cert.one
    cert.source_complete cert.tableMul_eq_mul cert.data_checks

/-- A nonempty certified search result identifies the table's computed standard
isomorphism type as the product of its certified factors. -/
theorem standardIsoTypeOfMulTable_eq_product {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoSearchResult G)
    (hne : cert.sourceElems.length ≠ 0) :
    standardIsoTypeOfMulTable cert.sourceElems cert.one cert.tableMul =
      StandardGroupIsoType.product cert.factors :=
  standardIsoTypeOfMulTable_eq_product_of_certified_search_eq hne cert.search_eq

/-- A nonempty certified search result extracts a standard type in
invariant-factor normal form. -/
theorem standardIsoTypeOfMulTable_exists_product_isInvariantFactorList {G : Type*} [Mul G]
    [DecidableEq G] (cert : CertifiedTableStandardIsoSearchResult G)
    (hne : cert.sourceElems.length ≠ 0) :
    ∃ ns, standardIsoTypeOfMulTable cert.sourceElems cert.one cert.tableMul =
        StandardGroupIsoType.product ns ∧
      isInvariantFactorList ns = true := by
  exact ⟨cert.factors, cert.standardIsoTypeOfMulTable_eq_product hne,
    cert.factors_isInvariantFactorList⟩

end CertifiedTableStandardIsoSearchResult

/-- A proof-carrying standard-type classification of a multiplication table.

This packages the computed `StandardGroupIsoType`, its invariant-factor list,
the equality with `standardIsoTypeOfMulTable`, and the actual multiplicative
equivalence certificate to the standard product. -/
structure CertifiedTableStandardIsoType (G : Type*) [Mul G] [DecidableEq G] where
  /-- Listed source elements used by the classifier. -/
  sourceElems : List G
  /-- Table multiplication used by the classifier. -/
  tableMul : G → G → G
  /-- Identity element used by the classifier. -/
  one : G
  /-- Computed standard isomorphism type. -/
  isoType : StandardGroupIsoType
  /-- Invariant factors represented by the computed standard type. -/
  factors : List ℕ
  /-- The computed standard type is the product attached to `factors`. -/
  isoType_eq : isoType = StandardGroupIsoType.product factors
  /-- The raw executable classifier returns this standard type. -/
  classifier_eq : standardIsoTypeOfMulTable sourceElems one tableMul = isoType
  /-- The invariant factors are in executable invariant-factor normal form. -/
  factors_isInvariantFactorList : isInvariantFactorList factors = true
  /-- Multiplicative equivalence certificate to the standard product. -/
  productCertificate : StandardZModProductMulEquivCertificate G factors

/-- Predicate expressing that `ns` is a standard invariant-factor classification
of a multiplicative type `G`. -/
structure IsInvariantFactorClassification (G : Type*) [Mul G] (ns : List ℕ) : Prop where
  /-- The factors are in executable invariant-factor normal form. -/
  factors_isInvariantFactorList : isInvariantFactorList ns = true
  /-- The group is multiplicatively equivalent to the standard product. -/
  nonempty_mulEquiv : Nonempty (G ≃* standardZModProduct ns)

namespace IsInvariantFactorClassification

/-- Transport an invariant-factor classification backward across a multiplicative
equivalence. -/
theorem ofMulEquiv {G H : Type*} [Mul G] [Mul H] {ns : List ℕ}
    (e : G ≃* H) (h : IsInvariantFactorClassification H ns) :
    IsInvariantFactorClassification G ns := by
  rcases h.nonempty_mulEquiv with ⟨toStd⟩
  exact ⟨h.factors_isInvariantFactorList, ⟨e.trans toStd⟩⟩

end IsInvariantFactorClassification

namespace CertifiedTableStandardIsoType

/-- Convert a certified standard-type classification into a multiplicative
equivalence to its computed target. -/
def toMulEquivTarget {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoType G) : G ≃* cert.isoType.target := by
  rw [cert.isoType_eq]
  exact cert.productCertificate.toMulEquiv

/-- Convert a certified standard-type classification into a multiplicative
equivalence to the raw classifier target. -/
def toMulEquivClassifierTarget {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoType G) :
    G ≃* (standardIsoTypeOfMulTable cert.sourceElems cert.one cert.tableMul).target := by
  rw [cert.classifier_eq]
  exact cert.toMulEquivTarget

/-- Build a certified standard-type classification from a certified table search
result on a nonempty table. -/
def ofCertifiedSearch {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoSearchResult G)
    (hne : cert.sourceElems.length ≠ 0) : CertifiedTableStandardIsoType G where
  sourceElems := cert.sourceElems
  tableMul := cert.tableMul
  one := cert.one
  isoType := StandardGroupIsoType.product cert.factors
  factors := cert.factors
  isoType_eq := rfl
  classifier_eq := cert.standardIsoTypeOfMulTable_eq_product hne
  factors_isInvariantFactorList := cert.factors_isInvariantFactorList
  productCertificate := cert.toMulEquivCertificate

/-- A proof-carrying classifier result satisfies the invariant-factor
classification predicate for its factor list. -/
theorem isInvariantFactorClassification {G : Type*} [Mul G] [DecidableEq G]
    (cert : CertifiedTableStandardIsoType G) :
    IsInvariantFactorClassification G cert.factors :=
  ⟨cert.factors_isInvariantFactorList, ⟨cert.productCertificate.toMulEquiv⟩⟩

/-- The raw executable classifier output attached to a proof-carrying result is
an invariant-factor classification. -/
theorem exists_isInvariantFactorClassification_of_classifier {G : Type*}
    [Mul G] [DecidableEq G] (cert : CertifiedTableStandardIsoType G) :
    ∃ ns, standardIsoTypeOfMulTable cert.sourceElems cert.one cert.tableMul =
        StandardGroupIsoType.product ns ∧
      IsInvariantFactorClassification G ns :=
  ⟨cert.factors, by rw [cert.classifier_eq, cert.isoType_eq],
    cert.isInvariantFactorClassification⟩

end CertifiedTableStandardIsoType

/-- A certified executable facade result can be upgraded to a proof-carrying
standard classifier result once the source enumeration and table multiplication
are identified with the ambient type. -/
theorem exists_certifiedTableStandardIsoType_of_certifiedStandardIsoTypeOfMulTable_eq_product
    {G : Type*} [Mul G] [DecidableEq G]
    {sourceElems : List G} {one : G} {tableMul : G → G → G} {ns : List ℕ}
    (hcert : certifiedStandardIsoTypeOfMulTable? sourceElems one tableMul =
      some (StandardGroupIsoType.product ns))
    (source_complete : ∀ x : G, x ∈ sourceElems)
    (tableMul_eq_mul : ∀ x y, tableMul x y = x * y) :
    ∃ cert : CertifiedTableStandardIsoType G,
      cert.sourceElems = sourceElems ∧ cert.tableMul = tableMul ∧ cert.one = one ∧
        cert.isoType = StandardGroupIsoType.product ns := by
  obtain ⟨result, hsearch, hcheck, hfactors⟩ :=
    exists_search_result_of_certifiedStandardIsoTypeOfMulTable_eq_product hcert
  have hne : sourceElems.length ≠ 0 := by
    intro hzero
    unfold certifiedStandardIsoTypeOfMulTable? at hcert
    simp [hzero] at hcert
  let cert : CertifiedTableStandardIsoType G :=
    { sourceElems := sourceElems
      tableMul := tableMul
      one := one
      isoType := StandardGroupIsoType.product result.factors
      factors := result.factors
      isoType_eq := rfl
      classifier_eq := standardIsoTypeOfMulTable_eq_product_of_certified_search_eq hne hsearch
      factors_isInvariantFactorList :=
        result.factors_isInvariantFactorList_of_certificateDataChecks hcheck
      productCertificate :=
        result.toMulEquivCertificateOfTableMulOfCertifiedChecks tableMul one
          source_complete tableMul_eq_mul hcheck }
  refine ⟨cert, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · rfl
  · change StandardGroupIsoType.product result.factors = StandardGroupIsoType.product ns
    rw [hfactors]

/-- A successful certificate-aware table search semantically classifies the raw
invariant factors computed from the same multiplication table. -/
theorem isInvariantFactorClassification_of_tableCertifiedStandardIsoSearchResult?_eq_some
    {G : Type*} [Mul G] [DecidableEq G]
    {sourceElems : List G} {one : G} {tableMul : G → G → G}
    {result : TableStandardIsoSearchResult G}
    (hsearch : tableCertifiedStandardIsoSearchResult? sourceElems one tableMul = some result)
    (source_complete : ∀ x : G, x ∈ sourceElems)
    (tableMul_eq_mul : ∀ x y, tableMul x y = x * y) :
    IsInvariantFactorClassification G
      (invariantFactorsOfMulTable sourceElems one tableMul) := by
  have hcheck := certificateDataChecks_of_tableCertifiedStandardIsoSearchResult?_eq_some
    hsearch
  have hfactors :=
    factors_eq_invariantFactorsOfMulTable_of_tableCertifiedStandardIsoSearchResult?_eq_some
      hsearch
  have hcert :
      StandardZModProductMulEquivCertificate G result.factors :=
    result.toMulEquivCertificateOfTableMulOfCertifiedChecks tableMul one source_complete
      tableMul_eq_mul hcheck
  have hclass : IsInvariantFactorClassification G result.factors :=
    ⟨result.factors_isInvariantFactorList_of_certificateDataChecks hcheck,
      ⟨hcert.toMulEquiv⟩⟩
  simpa [hfactors] using hclass

/-- A successful certificate-aware table search identifies the raw standard type
output and semantically classifies the raw invariant factors. -/
theorem standardIsoTypeOfMulTable_classifies_rawInvariantFactors_of_certifiedSearch
    {G : Type*} [Mul G] [DecidableEq G]
    {sourceElems : List G} {one : G} {tableMul : G → G → G}
    {result : TableStandardIsoSearchResult G}
    (hne : sourceElems.length ≠ 0)
    (hsearch : tableCertifiedStandardIsoSearchResult? sourceElems one tableMul = some result)
    (source_complete : ∀ x : G, x ∈ sourceElems)
    (tableMul_eq_mul : ∀ x y, tableMul x y = x * y) :
    standardIsoTypeOfMulTable sourceElems one tableMul =
        StandardGroupIsoType.product (invariantFactorsOfMulTable sourceElems one tableMul) ∧
      IsInvariantFactorClassification G
        (invariantFactorsOfMulTable sourceElems one tableMul) := by
  have hproduct := standardIsoTypeOfMulTable_eq_product_of_certified_search_eq hne hsearch
  have hfactors :=
    factors_eq_invariantFactorsOfMulTable_of_tableCertifiedStandardIsoSearchResult?_eq_some
      hsearch
  exact ⟨by simpa [hfactors] using hproduct,
    isInvariantFactorClassification_of_tableCertifiedStandardIsoSearchResult?_eq_some
      hsearch source_complete tableMul_eq_mul⟩

/-- A successful certified executable facade result is a semantic
invariant-factor classification of the ambient multiplicative type. -/
theorem isInvariantFactorClassification_of_certifiedStandardIsoTypeOfMulTable_eq_product
    {G : Type*} [Mul G] [DecidableEq G]
    {sourceElems : List G} {one : G} {tableMul : G → G → G} {ns : List ℕ}
    (hcert : certifiedStandardIsoTypeOfMulTable? sourceElems one tableMul =
      some (StandardGroupIsoType.product ns))
    (source_complete : ∀ x : G, x ∈ sourceElems)
    (tableMul_eq_mul : ∀ x y, tableMul x y = x * y) :
    IsInvariantFactorClassification G ns := by
  obtain ⟨cert, _, _, _, hiso⟩ :=
    exists_certifiedTableStandardIsoType_of_certifiedStandardIsoTypeOfMulTable_eq_product
      hcert source_complete tableMul_eq_mul
  have hclass : IsInvariantFactorClassification G cert.factors :=
    cert.isInvariantFactorClassification
  have hfactors : cert.factors = ns := by
    rw [cert.isoType_eq] at hiso
    exact StandardGroupIsoType.product.inj hiso
  simpa [hfactors] using hclass

/-- A successful certified executable facade output gives both the raw standard
isomorphism type and the semantic invariant-factor classification. -/
theorem certifiedStandardIsoTypeOfMulTable_classifies
    {G : Type*} [Mul G] [DecidableEq G]
    {sourceElems : List G} {one : G} {tableMul : G → G → G} {ns : List ℕ}
    (hcert : certifiedStandardIsoTypeOfMulTable? sourceElems one tableMul =
      some (StandardGroupIsoType.product ns))
    (source_complete : ∀ x : G, x ∈ sourceElems)
    (tableMul_eq_mul : ∀ x y, tableMul x y = x * y) :
    standardIsoTypeOfMulTable sourceElems one tableMul = StandardGroupIsoType.product ns ∧
      IsInvariantFactorClassification G ns := by
  have hraw :
      standardIsoTypeOfMulTable sourceElems one tableMul = StandardGroupIsoType.product ns :=
    (standardIsoTypeOfMulTable_eq_product_and_isInvariantFactorList_of_certifiedStandardIsoType
      hcert).1
  exact ⟨hraw,
    isInvariantFactorClassification_of_certifiedStandardIsoTypeOfMulTable_eq_product
      hcert source_complete tableMul_eq_mul⟩

/-- Run the certified executable standard-type facade and return a proof-carrying
invariant-factor classification when it succeeds with a product output. -/
def certifiedInvariantFactorClassification? {G : Type*} [Mul G] [DecidableEq G]
    (sourceElems : List G) (one : G) (tableMul : G → G → G)
    (source_complete : ∀ x : G, x ∈ sourceElems)
    (tableMul_eq_mul : ∀ x y, tableMul x y = x * y) :
    Option { ns : List ℕ //
      standardIsoTypeOfMulTable sourceElems one tableMul = StandardGroupIsoType.product ns ∧
        IsInvariantFactorClassification G ns } :=
  match certifiedStandardIsoTypeOfMulTable? sourceElems one tableMul with
  | some (StandardGroupIsoType.product ns) =>
      if hcert : certifiedStandardIsoTypeOfMulTable? sourceElems one tableMul =
          some (StandardGroupIsoType.product ns) then
        some ⟨ns,
          certifiedStandardIsoTypeOfMulTable_classifies hcert source_complete tableMul_eq_mul⟩
      else
        none
  | some (StandardGroupIsoType.unknown _) => none
  | none => none

/-- If the certified facade succeeds with a product, then the proof-carrying
invariant-factor classifier succeeds with the same factors. -/
theorem certifiedInvariantFactorClassification?_eq_some_of_facade_eq_product
    {G : Type*} [Mul G] [DecidableEq G]
    {sourceElems : List G} {one : G} {tableMul : G → G → G} {ns : List ℕ}
    (hcert : certifiedStandardIsoTypeOfMulTable? sourceElems one tableMul =
      some (StandardGroupIsoType.product ns))
    (source_complete : ∀ x : G, x ∈ sourceElems)
    (tableMul_eq_mul : ∀ x y, tableMul x y = x * y) :
    ∃ hclass,
      certifiedInvariantFactorClassification? sourceElems one tableMul source_complete
          tableMul_eq_mul = some ⟨ns, hclass⟩ := by
  have hclass := certifiedStandardIsoTypeOfMulTable_classifies hcert source_complete tableMul_eq_mul
  refine ⟨hclass, ?_⟩
  simp [certifiedInvariantFactorClassification?, hcert]

/-- If a full certificate-data candidate is present in the finite generator
search space, then the proof-carrying invariant-factor classifier succeeds with
the raw invariant factors. -/
theorem exists_certifiedInvariantFactorClassification?_eq_some_of_certificateDataChecks
    {G : Type*} [Mul G] [DecidableEq G]
    {sourceElems : List G} {one : G} {tableMul : G → G → G} {gens : List G}
    (source_complete : ∀ x : G, x ∈ sourceElems)
    (tableMul_eq_mul : ∀ x y, tableMul x y = x * y)
    (hne : sourceElems.length ≠ 0)
    (hmem : gens ∈ tableGeneratorTuples sourceElems
      (invariantFactorsOfMulTable sourceElems one tableMul).length)
    (hcheck :
      ({ factors := invariantFactorsOfMulTable sourceElems one tableMul, generators := gens } :
        TableStandardIsoSearchResult G).certificateDataChecks sourceElems tableMul one = true) :
    ∃ hclass,
      certifiedInvariantFactorClassification? sourceElems one tableMul source_complete
          tableMul_eq_mul =
        some ⟨invariantFactorsOfMulTable sourceElems one tableMul, hclass⟩ := by
  have hcert :=
    certifiedStandardIsoTypeOfMulTable?_eq_some_of_certificateDataChecks hne hmem hcheck
  exact certifiedInvariantFactorClassification?_eq_some_of_facade_eq_product hcert
    source_complete tableMul_eq_mul

/-- A successful proof-carrying invariant-factor classifier returns exactly the
raw Smith/invariant-factor output computed from the same multiplication table. -/
theorem factors_eq_invariantFactorsOfMulTable_of_certifiedInvariantFactorClassification?_eq_some
    {G : Type*} [Mul G] [DecidableEq G]
    {sourceElems : List G} {one : G} {tableMul : G → G → G}
    {source_complete : ∀ x : G, x ∈ sourceElems}
    {tableMul_eq_mul : ∀ x y, tableMul x y = x * y}
    {result : { ns : List ℕ //
      standardIsoTypeOfMulTable sourceElems one tableMul = StandardGroupIsoType.product ns ∧
        IsInvariantFactorClassification G ns }}
    (hresult :
      certifiedInvariantFactorClassification? sourceElems one tableMul source_complete
        tableMul_eq_mul = some result) :
    result.1 = invariantFactorsOfMulTable sourceElems one tableMul := by
  unfold certifiedInvariantFactorClassification? at hresult
  cases hcert : certifiedStandardIsoTypeOfMulTable? sourceElems one tableMul with
  | none =>
      simp [hcert] at hresult
  | some isoType =>
      cases isoType with
      | unknown card =>
          simp [hcert] at hresult
      | product ns =>
          simp only [hcert, ↓reduceDIte, Option.some.injEq] at hresult
          cases hresult
          obtain ⟨searchResult, hsearch, _hcheck, hfactors⟩ :=
            exists_search_result_of_certifiedStandardIsoTypeOfMulTable_eq_product hcert
          exact hfactors.symm.trans
            (factors_eq_invariantFactorsOfMulTable_of_tableCertifiedStandardIsoSearchResult?_eq_some
              hsearch)

/-- On a valid table, the executable killed-by-`p ^ k` count is the cardinality
of the ambient killed subgroup predicate. -/
theorem tableKilledByPrimePowerCount_eq_card_killed
    {G : Type*} [CommGroup G] [DecidableEq G] (table : ValidMulTable G) (p k : ℕ) :
    tableKilledByPrimePowerCount table.elems table.tableOne table.tableMul p k =
      table.killedCard (p ^ k) := by
  letI : Fintype G := table.fintype
  have hpred :
      (fun x : G => decide (tablePow table.tableMul table.tableOne x (p ^ k) = table.tableOne)) =
        (fun x : G => decide (x ^ (p ^ k) = 1)) := by
    funext x
    rw [tablePow_eq_pow_of_table table.tableOne_eq_one table.tableMul_eq_mul x (p ^ k),
      table.tableOne_eq_one]
  rw [tableKilledByPrimePowerCount, hpred]
  unfold ValidMulTable.killedCard
  exact length_filter_eq_card_subtype_of_complete_nodup table.elems table.elems_complete
    table.elems_nodup (fun x : G => x ^ (p ^ k) = 1)

/-- On a valid table, the killed-count logarithm is the prime multiplicity of the
ambient killed predicate cardinality. -/
theorem tableKilledPrimeLog_eq_primeMultiplicity_card_killed
    {G : Type*} [CommGroup G] [DecidableEq G] (table : ValidMulTable G) (p k : ℕ) :
    tableKilledPrimeLog table.elems table.tableOne table.tableMul p k =
      primeMultiplicity p (table.killedCard (p ^ k)) := by
  rw [tableKilledPrimeLog, tableKilledByPrimePowerCount_eq_card_killed]

/-- On a valid table, `tablePrimaryRankAtLeast` is the finite difference of the
prime multiplicities of ambient killed-predicate cardinalities. -/
theorem tablePrimaryRankAtLeast_eq_primeMultiplicity_card_killed_sub
    {G : Type*} [CommGroup G] [DecidableEq G] (table : ValidMulTable G) (p k : ℕ) :
    tablePrimaryRankAtLeast table.elems table.tableOne table.tableMul p k =
      primeMultiplicity p (table.killedCard (p ^ k)) -
        primeMultiplicity p (table.killedCard (p ^ (k - 1))) := by
  rw [tablePrimaryRankAtLeast]
  rw [tableKilledPrimeLog_eq_primeMultiplicity_card_killed]
  rw [tableKilledPrimeLog_eq_primeMultiplicity_card_killed]

/-- If the ambient killed-cardinality profile of a valid table is the profile
attached to a list of primary exponents, then the executable primary
reconstruction repeats each `p ^ k` with the exact exponent multiplicity. -/
theorem primaryInvariantPowersOfValidTable_eq_countEq_of_killedCardProfile
    {G : Type*} [CommGroup G] [DecidableEq G] (table : ValidMulTable G)
    {p : ℕ} {exps : List ℕ}
    (hrank : ∀ k,
      primeMultiplicity p (table.killedCard (p ^ k)) -
        primeMultiplicity p (table.killedCard (p ^ (k - 1))) =
          primaryRankAtLeastOfExponents exps k) :
    primaryInvariantPowersOfMulTable table.elems table.tableOne table.tableMul p =
      (positiveIndices (primeMultiplicity p table.elems.length)).flatMap fun k =>
        List.replicate (exponentCountEq exps k) (p ^ k) := by
  apply primaryInvariantPowersOfMulTable_eq_countEq_of_rankAtLeast
  intro k
  rw [tablePrimaryRankAtLeast_eq_primeMultiplicity_card_killed_sub]
  exact hrank k

/-- A valid table whose certificate-aware search succeeds is classified by the
computed invariant factors. -/
theorem invariantFactorsOfMulTable_correct_of_certifiedSearch
    {G : Type*} [CommGroup G] [DecidableEq G] (table : ValidMulTable G)
    {result : TableStandardIsoSearchResult G}
    (hsearch :
      tableCertifiedStandardIsoSearchResult? table.elems table.tableOne table.tableMul =
        some result) :
    IsInvariantFactorClassification G table.invariantFactors := by
  simpa [ValidMulTable.invariantFactors] using
    isInvariantFactorClassification_of_tableCertifiedStandardIsoSearchResult?_eq_some
      hsearch table.elems_complete table.tableMul_eq_mul

/-- Extract a multiplicative equivalence from a successful certificate-aware
search on a valid table. -/
noncomputable def certifiedMulEquivOfTableOfSearch
    {G : Type*} [CommGroup G] [DecidableEq G] (table : ValidMulTable G)
    {result : TableStandardIsoSearchResult G}
    (hsearch :
      tableCertifiedStandardIsoSearchResult? table.elems table.tableOne table.tableMul =
        some result) :
    G ≃* standardZModProduct table.invariantFactors :=
  Classical.choice
    (invariantFactorsOfMulTable_correct_of_certifiedSearch table hsearch).nonempty_mulEquiv

/-- If the computed invariant factors are known to realize the ambient group,
then the table classifier is correct.

This lemma isolates the remaining hard part of `invariantFactorsOfMulTable_correct`:
constructing the equivalence to the standard product attached to the killed-count
output. -/
theorem invariantFactorsOfMulTable_correct_of_equiv
    {G : Type*} [CommGroup G] [DecidableEq G] (table : ValidMulTable G)
    (hEquiv : Nonempty (G ≃* standardZModProduct table.invariantFactors)) :
    IsInvariantFactorClassification G table.invariantFactors :=
  ⟨invariantFactorsOfMulTable_isInvariantFactorList table.elems table.tableOne table.tableMul,
    hEquiv⟩

/-- **Correctness of the killed-count invariant-factor classifier.**

For a valid finite abelian multiplication table, the list returned by
`invariantFactorsOfMulTable` is an invariant-factor normal form and the ambient
commutative group is multiplicatively equivalent to the corresponding standard
product.

This is the main theorem targeted by the standalone `FiniteAbelianSmith`
project. -/
theorem invariantFactorsOfMulTable_correct {G : Type*} [CommGroup G] [DecidableEq G]
    (table : ValidMulTable G) :
    IsInvariantFactorClassification G table.invariantFactors := by
  apply invariantFactorsOfMulTable_correct_of_equiv
  letI : Fintype G := table.fintype
  haveI : Finite G := table.finite
  classical
  rcases CommGroup.equiv_prod_multiplicative_zmod_of_finite G with
    ⟨ι, hι, n, _hn, hstructure⟩
  letI : Fintype ι := hι
  have hprimary : ∀ p,
      primaryInvariantPowersOfMulTable table.elems table.tableOne table.tableMul p =
        (positiveIndices (primeMultiplicity p table.elems.length)).flatMap fun k =>
          List.replicate (exponentCountEq (primaryExponentsOfDecomposition n p) k) (p ^ k) := by
    intro p
    apply primaryInvariantPowersOfValidTable_eq_countEq_of_killedCardProfile
    intro k
    unfold ValidMulTable.killedCard
    exact killedCardRank_eq_primaryRankAtLeastOfDecomposition
      (G := G) (n := n) hstructure p k
  -- Remaining mathematical step: prove that the killed-count output agrees with
  -- the invariant-factor decomposition supplied by the finite abelian group
  -- structure theorem. The local fact `hprimary` is now the precise bridge from
  -- that decomposition's killed profile to each executable primary component.
  sorry

/-- Extract the certified multiplicative equivalence supplied by
`invariantFactorsOfMulTable_correct`. -/
noncomputable def certifiedMulEquivOfTable {G : Type*} [CommGroup G] [DecidableEq G]
    (table : ValidMulTable G) :
    G ≃* standardZModProduct table.invariantFactors :=
  Classical.choice (invariantFactorsOfMulTable_correct table).nonempty_mulEquiv

/-- The invariant factors computed from a valid table are in executable normal
form. -/
theorem invariantFactorsOfMulTable_isInvariantFactorList_of_validTable
    {G : Type*} [CommGroup G] [DecidableEq G] (table : ValidMulTable G) :
    isInvariantFactorList table.invariantFactors = true :=
  invariantFactorsOfMulTable_isInvariantFactorList table.elems table.tableOne table.tableMul

end FiniteAbelianSmith
