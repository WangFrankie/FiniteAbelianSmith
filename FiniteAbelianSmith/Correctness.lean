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

/-- If a valid table is equivalent to a cyclic product decomposition, then its
executable invariant factors are the primary-component combiner applied to the
decomposition exponent profiles for the table-cardinality primes. -/
theorem invariantFactorsOfValidTable_eq_decompositionPrimaryComponents
    {G : Type*} [CommGroup G] [DecidableEq G] (table : ValidMulTable G)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (hn : ∀ i, n i ≠ 0)
    (hstructure : Nonempty (G ≃* ((i : ι) → Multiplicative (ZMod (n i))))) :
    table.invariantFactors =
      invariantFactorsOfPrimaryComponents
        ((distinctPrimeFactors table.elems.length).map fun p =>
          (positiveIndices (primeMultiplicity p table.elems.length)).flatMap fun k =>
            List.replicate (exponentCountEq (primaryExponentsOfDecomposition n p) k)
              (p ^ k)) := by
  unfold ValidMulTable.invariantFactors invariantFactorsOfMulTable
  letI : Fintype G := table.fintype
  congr 1
  apply List.map_congr_left
  intro p hp
  apply primaryInvariantPowersOfValidTable_eq_countEq_of_killedCardProfile
  intro k
  unfold ValidMulTable.killedCard
  exact killedCardRank_eq_primaryRankAtLeastOfDecomposition
    (G := G) (n := n) hn hstructure (prime_of_mem_distinctPrimeFactors hp) k

/-- The cardinality of a finite indexed product of cyclic factors is the product
of their orders. -/
theorem natCard_cyclicProduct_eq_prod_orders
    {ι : Type*} [Fintype ι] (n : ι → ℕ) :
    Nat.card ((i : ι) → Multiplicative (ZMod (n i))) = ∏ i, n i := by
  rw [Nat.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod (n i)) ≃ ZMod (n i))]
  exact Nat.card_zmod (n i)

/-- Multiplicative form of `ZMod.prodEquivPi`, used for CRT splitting of cyclic
factors into coprime cyclic factors. -/
noncomputable def multiplicativeZModProdEquivPi
    {ι : Type*} [Fintype ι] (a : ι → ℕ)
    (coprime : Pairwise (Function.onFun Nat.Coprime a)) :
    Multiplicative (ZMod (∏ i, a i)) ≃* ((i : ι) → Multiplicative (ZMod (a i))) :=
  AddEquiv.toMultiplicative ((ZMod.prodEquivPi a coprime).toAddEquiv)

/-- The `Multiplicative` type synonym distributes over additive products. -/
def multiplicativeProdMulEquiv {A B : Type*} [Add A] [Add B] :
    Multiplicative (A × B) ≃* Multiplicative A × Multiplicative B where
  toFun x := (Multiplicative.ofAdd x.toAdd.1, Multiplicative.ofAdd x.toAdd.2)
  invFun x := Multiplicative.ofAdd (x.1.toAdd, x.2.toAdd)
  left_inv x := by
    cases x
    rfl
  right_inv x := by
    cases x with
    | mk a b =>
        cases a
        cases b
        rfl
  map_mul' x y := by
    cases x
    cases y
    rfl

/-- Binary multiplicative CRT for coprime `ZMod` factors. -/
noncomputable def multiplicativeZModMulEquivProd (m n : ℕ) (h : m.Coprime n) :
    Multiplicative (ZMod (m * n)) ≃* Multiplicative (ZMod m) × Multiplicative (ZMod n) :=
  (AddEquiv.toMultiplicative ((ZMod.chineseRemainder h).toAddEquiv)).trans
    multiplicativeProdMulEquiv

/-- Prime-power factors attached to distinct prime factors of `n` are pairwise
coprime. -/
theorem primaryPowerFactors_pairwise_coprime (n : ℕ) :
    Pairwise (Function.onFun Nat.Coprime
      (fun p : {p // p ∈ distinctPrimeFactors n} => p.1 ^ primeMultiplicity p.1 n)) := by
  intro p q hpq
  apply Nat.Coprime.pow
  have hpprime : p.1.Prime := prime_of_mem_distinctPrimeFactors p.2
  have hqprime : q.1.Prime := prime_of_mem_distinctPrimeFactors q.2
  rw [hpprime.coprime_iff_not_dvd]
  intro hdiv
  have hpqval : p.1 = q.1 := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hdiv
  exact hpq (Subtype.ext hpqval)

/-- The product of the primary powers attached to all distinct prime factors of
`n` is `n`. -/
theorem prod_primaryPowerFactors_eq (n : ℕ) (hn : n ≠ 0) :
    (∏ p : {p // p ∈ distinctPrimeFactors n}, p.1 ^ primeMultiplicity p.1 n) = n := by
  apply Nat.eq_of_factorization_eq
  · apply Finset.prod_ne_zero_iff.mpr
    intro p _
    exact pow_ne_zero _ (prime_of_mem_distinctPrimeFactors p.2).ne_zero
  · exact hn
  intro q
  rw [Nat.factorization_prod_apply]
  · by_cases hqmem : q ∈ distinctPrimeFactors n
    · have hqprime : q.Prime := prime_of_mem_distinctPrimeFactors hqmem
      rw [show
        (∑ x : {p // p ∈ distinctPrimeFactors n},
            (x.1 ^ primeMultiplicity x.1 n).factorization q) =
          (q ^ primeMultiplicity q n).factorization q by
        have hsum :
            (∑ x : {p // p ∈ distinctPrimeFactors n},
                (x.1 ^ primeMultiplicity x.1 n).factorization q) =
              (((⟨q, hqmem⟩ : {p // p ∈ distinctPrimeFactors n}).1 ^
                primeMultiplicity ((⟨q, hqmem⟩ : {p // p ∈ distinctPrimeFactors n}).1) n)
                  ).factorization q := by
          apply Finset.sum_eq_single (⟨q, hqmem⟩ : {p // p ∈ distinctPrimeFactors n})
          · intro b _ hb
            have hbne : b.1 ≠ q := by
              intro h
              exact hb (Subtype.ext h)
            rw [Nat.Prime.factorization_pow (prime_of_mem_distinctPrimeFactors b.2)]
            simp [hbne]
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
        simpa using hsum]
      rw [Nat.Prime.factorization_pow hqprime]
      simp [primeMultiplicity, Nat.primeFactorsList_count_eq]
    · have hqcount : primeMultiplicity q n = 0 := by
        unfold primeMultiplicity
        exact List.count_eq_zero.mpr (by
          intro hmem
          exact hqmem (by simpa [distinctPrimeFactors, List.mem_eraseDups] using hmem))
      have hleft :
          (∑ x : {p // p ∈ distinctPrimeFactors n},
              (x.1 ^ primeMultiplicity x.1 n).factorization q) = 0 := by
        apply Finset.sum_eq_zero
        intro p _
        have hpne : p.1 ≠ q := by
          intro h
          apply hqmem
          simpa [h] using p.2
        rw [Nat.Prime.factorization_pow (prime_of_mem_distinctPrimeFactors p.2)]
        simp [hpne]
      rw [hleft]
      simpa [primeMultiplicity, Nat.primeFactorsList_count_eq] using hqcount.symm
  · intro p _
    exact pow_ne_zero _ (prime_of_mem_distinctPrimeFactors p.2).ne_zero

/-- CRT splitting of one cyclic factor into its primary-power factors. -/
noncomputable def multiplicativeZModPrimaryPowerProductEquiv (n : ℕ) (hn : n ≠ 0) :
    Multiplicative (ZMod n) ≃*
      ((p : {p // p ∈ distinctPrimeFactors n}) →
        Multiplicative (ZMod (p.1 ^ primeMultiplicity p.1 n))) := by
  have hprod :
      (∏ p : {p // p ∈ distinctPrimeFactors n}, p.1 ^ primeMultiplicity p.1 n) = n :=
    prod_primaryPowerFactors_eq n hn
  exact (AddEquiv.toMultiplicative ((ZMod.ringEquivCongr hprod.symm).toAddEquiv)).trans
    (multiplicativeZModProdEquivPi
      (fun p : {p // p ∈ distinctPrimeFactors n} => p.1 ^ primeMultiplicity p.1 n)
      (primaryPowerFactors_pairwise_coprime n))

/-- Apply the single-cyclic-factor CRT split across an indexed product of cyclic
factors. -/
noncomputable def cyclicProduct_mulEquiv_primaryPowerMatrix
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) :
    ((i : ι) → Multiplicative (ZMod (n i))) ≃*
      ((i : ι) → (p : {p // p ∈ distinctPrimeFactors (n i)}) →
        Multiplicative (ZMod (p.1 ^ primeMultiplicity p.1 (n i)))) :=
  MulEquiv.piCongrRight fun i => multiplicativeZModPrimaryPowerProductEquiv (n i) (hn i)

/-- Flatten the two-level matrix of primary-power factors into a Sigma-indexed
product. -/
noncomputable def primaryPowerMatrix_mulEquiv_sigma {ι : Type*} (n : ι → ℕ) :
    (((i : ι) → (p : {p // p ∈ distinctPrimeFactors (n i)}) →
        Multiplicative (ZMod (p.1 ^ primeMultiplicity p.1 (n i))))) ≃*
      ((x : Sigma fun i => {p // p ∈ distinctPrimeFactors (n i)}) →
        Multiplicative (ZMod (x.2.1 ^ primeMultiplicity x.2.1 (n x.1)))) where
  toFun f x := f x.1 x.2
  invFun g i p := g ⟨i, p⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- A prime appearing in one cyclic factor also appears among the prime factors
of the total product order. -/
theorem mem_distinctPrimeFactors_prod_of_mem_factor
    {ι : Type*} [Fintype ι] {n : ι → ℕ} {N : ℕ}
    (hN : N = ∏ i, n i) (hn : ∀ i, n i ≠ 0) {i : ι} {p : ℕ}
    (hp : p ∈ distinctPrimeFactors (n i)) :
    p ∈ distinctPrimeFactors N := by
  have hpprime : p.Prime := prime_of_mem_distinctPrimeFactors hp
  have hpFactors : p ∈ (n i).primeFactorsList := by
    simpa [distinctPrimeFactors, List.mem_eraseDups] using hp
  have hpdvd_i : p ∣ n i := ((Nat.mem_primeFactorsList (hn i)).mp hpFactors).2
  have hpdvd_prod : p ∣ ∏ j, n j :=
    dvd_trans hpdvd_i (Finset.dvd_prod_of_mem (fun j => n j) (Finset.mem_univ i))
  have hNne : N ≠ 0 := by
    rw [hN]
    exact Finset.prod_ne_zero_iff.mpr (by
      intro j _
      exact hn j)
  have hpFactorsN : p ∈ N.primeFactorsList :=
    (Nat.mem_primeFactorsList hNne).mpr ⟨hpprime, by simpa [hN] using hpdvd_prod⟩
  simpa [distinctPrimeFactors, List.mem_eraseDups] using hpFactorsN

/-- Reindex local prime factors by the global prime and then by source cyclic
factor. -/
def localPrimaryIndexEquivGlobalPrime
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) {N : ℕ}
    (hN : N = ∏ i, n i) :
    (Sigma fun i => {p // p ∈ distinctPrimeFactors (n i)}) ≃
      (Sigma fun p : {p // p ∈ distinctPrimeFactors N} =>
        {i : ι // p.1 ∈ distinctPrimeFactors (n i)}) where
  toFun x :=
    ⟨⟨x.2.1, mem_distinctPrimeFactors_prod_of_mem_factor hN hn x.2.2⟩,
      ⟨x.1, x.2.2⟩⟩
  invFun x := ⟨x.2.1, ⟨x.1.1, x.2.2⟩⟩
  left_inv x := by
    rcases x with ⟨i, ⟨p, hp⟩⟩
    rfl
  right_inv x := by
    rcases x with ⟨⟨p, hpN⟩, ⟨i, hp⟩⟩
    simp

/-- Reindex the flattened local primary-power product by global prime first. -/
noncomputable def primaryPowerSigmaLocal_mulEquiv_globalPrime
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0) {N : ℕ}
    (hN : N = ∏ i, n i) :
    ((x : Sigma fun i => {p // p ∈ distinctPrimeFactors (n i)}) →
        Multiplicative (ZMod (x.2.1 ^ primeMultiplicity x.2.1 (n x.1)))) ≃*
      ((x : Sigma fun p : {p // p ∈ distinctPrimeFactors N} =>
          {i : ι // p.1 ∈ distinctPrimeFactors (n i)}) →
        Multiplicative (ZMod (x.1.1 ^ primeMultiplicity x.1.1 (n x.2.1)))) where
  toFun f x := f ((localPrimaryIndexEquivGlobalPrime n hn hN).symm x)
  invFun g x := g ((localPrimaryIndexEquivGlobalPrime n hn hN) x)
  left_inv f := by
    funext x
    rfl
  right_inv g := by
    funext x
    simp [localPrimaryIndexEquivGlobalPrime]
  map_mul' f g := by
    funext x
    rfl

/-- Curry the global-prime Sigma product into a product over primes and then over
cyclic factors containing that prime. -/
noncomputable def globalPrimeSigma_mulEquiv_pi
    {ι : Type*} [Fintype ι] (n : ι → ℕ) {N : ℕ} :
    ((x : Sigma fun p : {p // p ∈ distinctPrimeFactors N} =>
        {i : ι // p.1 ∈ distinctPrimeFactors (n i)}) →
      Multiplicative (ZMod (x.1.1 ^ primeMultiplicity x.1.1 (n x.2.1)))) ≃*
      ((p : {p // p ∈ distinctPrimeFactors N}) →
        (i : {i : ι // p.1 ∈ distinctPrimeFactors (n i)}) →
          Multiplicative (ZMod (p.1 ^ primeMultiplicity p.1 (n i.1)))) where
  toFun f p i := f ⟨p, i⟩
  invFun g x := g x.1 x.2
  left_inv f := by
    funext x
    rfl
  right_inv g := by
    funext p i
    rfl
  map_mul' f g := by
    funext p i
    rfl

/-- A positive prime multiplicity is the same as membership in the
distinct-prime-factor list. -/
theorem primeMultiplicity_pos_iff_mem_distinctPrimeFactors {n p : ℕ} :
    0 < primeMultiplicity p n ↔ p ∈ distinctPrimeFactors n := by
  rw [primeMultiplicity, distinctPrimeFactors]
  constructor
  · intro h
    have hmem : p ∈ Nat.primeFactorsList n := List.count_pos_iff.mp h
    simpa [List.mem_eraseDups] using hmem
  · intro h
    have hmem : p ∈ Nat.primeFactorsList n := by
      simpa [List.mem_eraseDups] using h
    exact List.count_pos_iff.mpr hmem

/-- Reindex a fixed-prime row from prime-factor membership to positive exponent. -/
def localPrimeFactorIndexEquivPositiveExponent {ι : Type*} (n : ι → ℕ) (p : ℕ) :
    {i : ι // p ∈ distinctPrimeFactors (n i)} ≃
      {i : ι // 0 < primeMultiplicity p (n i)} where
  toFun i := ⟨i.1, primeMultiplicity_pos_iff_mem_distinctPrimeFactors.2 i.2⟩
  invFun i := ⟨i.1, primeMultiplicity_pos_iff_mem_distinctPrimeFactors.1 i.2⟩
  left_inv i := by
    rcases i with ⟨i, hi⟩
    simp
  right_inv i := by
    rcases i with ⟨i, hi⟩
    simp

/-- Reindex every global-prime row by positive exponent rather than factor-list
membership. -/
noncomputable def globalPrimeRows_mulEquiv_positiveExponentRows
    {ι : Type*} [Fintype ι] (n : ι → ℕ) {N : ℕ} :
    ((p : {p // p ∈ distinctPrimeFactors N}) →
      (i : {i : ι // p.1 ∈ distinctPrimeFactors (n i)}) →
        Multiplicative (ZMod (p.1 ^ primeMultiplicity p.1 (n i.1)))) ≃*
      ((p : {p // p ∈ distinctPrimeFactors N}) →
        (i : {i : ι // 0 < primeMultiplicity p.1 (n i)}) →
          Multiplicative (ZMod (p.1 ^ primeMultiplicity p.1 (n i.1)))) where
  toFun f p i := f p ((localPrimeFactorIndexEquivPositiveExponent n p.1).symm i)
  invFun g p i := g p ((localPrimeFactorIndexEquivPositiveExponent n p.1) i)
  left_inv f := by
    funext p i
    simp [localPrimeFactorIndexEquivPositiveExponent]
  right_inv g := by
    funext p i
    simp [localPrimeFactorIndexEquivPositiveExponent]
  map_mul' f g := by
    funext p i
    rfl

/-- Primary-power row for one global prime in the cyclic decomposition. -/
noncomputable def primaryComponentRowOfDecomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (N p : ℕ) : List ℕ :=
  (positiveIndices (primeMultiplicity p N)).flatMap fun k =>
    List.replicate (exponentCountEq (primaryExponentsOfDecomposition n p) k) (p ^ k)

/-- Primary-power rows for all global primes in the cyclic decomposition. -/
noncomputable def primaryComponentRowsOfDecomposition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (N : ℕ) : List (List ℕ) :=
  (distinctPrimeFactors N).map fun p => primaryComponentRowOfDecomposition n N p

/-- Uniform recursive product over a list of cyclic orders, with `ZMod 1` as the
empty product. -/
@[reducible]
def listedZModProduct : List ℕ → Type
  | [] => Multiplicative (ZMod 1)
  | n :: ns => Multiplicative (ZMod n) × listedZModProduct ns

@[reducible]
private def listedZModProductCommGroup : (ns : List ℕ) → CommGroup (listedZModProduct ns)
  | [] => inferInstance
  | _ :: ns => by
      letI := listedZModProductCommGroup ns
      infer_instance

@[reducible]
instance instCommGroupListedZModProduct (ns : List ℕ) : CommGroup (listedZModProduct ns) :=
  listedZModProductCommGroup ns

/-- Convert the uniform listed product to the repo's display-oriented recursive
standard product. -/
noncomputable def listedZModProduct_mulEquiv_standardZModProduct :
    (ns : List ℕ) → listedZModProduct ns ≃* standardZModProduct ns
  | [] => MulEquiv.refl _
  | n :: [] =>
      { toFun := fun x => x.1
        invFun := fun x => (x, 1)
        left_inv := by
          intro x
          cases x with
          | mk a b =>
              have hb : (1 : Multiplicative (ZMod 1)) = b := (Subsingleton.elim b 1).symm
              cases hb
              rfl
        right_inv := by
          intro x
          rfl
        map_mul' := by
          intro x y
          change (x * y).1 = x.1 * y.1
          rfl }
  | n :: m :: ns =>
      let eTail := listedZModProduct_mulEquiv_standardZModProduct (m :: ns)
      { toFun := fun x => (x.1, eTail x.2)
        invFun := fun x => (x.1, eTail.symm x.2)
        left_inv := by
          intro x
          cases x with
          | mk a b =>
              exact Prod.ext rfl (eTail.left_inv b)
        right_inv := by
          intro x
          cases x with
          | mk a b =>
              exact Prod.ext rfl (eTail.right_inv b)
        map_mul' := by
          intro x y
          ext
          · change (x * y).1 = x.1 * y.1
            rfl
          · exact eTail.map_mul x.2 y.2 }

/-- The uniform listed product is invariant under list permutation. -/
theorem listedZModProduct_mulEquiv_of_perm {ns ms : List ℕ}
    (h : ns.Perm ms) : Nonempty (listedZModProduct ns ≃* listedZModProduct ms) := by
  induction h with
  | nil => exact ⟨MulEquiv.refl _⟩
  | cons n h ih =>
      rcases ih with ⟨eTail⟩
      refine ⟨?_⟩
      exact
        { toFun := fun x => (x.1, eTail x.2)
          invFun := fun x => (x.1, eTail.symm x.2)
          left_inv := by
            intro x
            cases x with
            | mk a b => exact Prod.ext rfl (eTail.left_inv b)
          right_inv := by
            intro x
            cases x with
            | mk a b => exact Prod.ext rfl (eTail.right_inv b)
          map_mul' := by
            intro x y
            ext
            · change (x * y).1 = x.1 * y.1
              rfl
            · exact eTail.map_mul x.2 y.2 }
  | swap a b ns =>
      refine ⟨?_⟩
      exact
        { toFun := fun x => (x.2.1, (x.1, x.2.2))
          invFun := fun x => (x.2.1, (x.1, x.2.2))
          left_inv := by
            intro x
            cases x with
            | mk x1 x2 =>
                cases x2 with
                | mk x21 x22 => rfl
          right_inv := by
            intro x
            cases x with
            | mk x1 x2 =>
                cases x2 with
                | mk x21 x22 => rfl
          map_mul' := by
            intro x y
            ext <;> rfl }
  | trans h1 h2 ih1 ih2 =>
      rcases ih1 with ⟨e1⟩
      rcases ih2 with ⟨e2⟩
      exact ⟨e1.trans e2⟩

/-- Removing `1` factors from a uniform listed product does not change the group. -/
theorem listedZModProduct_mulEquiv_filter_ne_one (ns : List ℕ) :
    Nonempty (listedZModProduct ns ≃*
      listedZModProduct (ns.filter fun n => decide (n ≠ 1))) := by
  induction ns with
  | nil => exact ⟨MulEquiv.refl _⟩
  | cons n ns ih =>
      by_cases hn : n = 1
      · subst n
        have hfilter : List.filter (fun m => decide (m ≠ 1)) (1 :: ns) =
            List.filter (fun m => decide (m ≠ 1)) ns := by
          simp
        rw [hfilter]
        rcases ih with ⟨eTail⟩
        exact ⟨
          { toFun := fun x => eTail x.2
            invFun := fun y => (1, eTail.symm y)
            left_inv := by
              intro x
              cases x with
              | mk a b =>
                  have ha : (1 : Multiplicative (ZMod 1)) = a :=
                    (Subsingleton.elim a 1).symm
                  cases ha
                  exact Prod.ext rfl (eTail.left_inv b)
            right_inv := by
              intro y
              exact eTail.right_inv y
            map_mul' := by
              intro x y
              exact eTail.map_mul x.2 y.2 }⟩
      · have hfilter : List.filter (fun m => decide (m ≠ 1)) (n :: ns) =
            n :: List.filter (fun m => decide (m ≠ 1)) ns := by
          simp [hn]
        rw [hfilter]
        rcases ih with ⟨eTail⟩
        exact ⟨
          { toFun := fun x => (x.1, eTail x.2)
            invFun := fun y => (y.1, eTail.symm y.2)
            left_inv := by
              intro x
              cases x with
              | mk a b => exact Prod.ext rfl (eTail.left_inv b)
            right_inv := by
              intro y
              cases y with
              | mk a b => exact Prod.ext rfl (eTail.right_inv b)
            map_mul' := by
              intro x y
              ext
              · rfl
              · exact eTail.map_mul x.2 y.2 }⟩

/-- Removing `1` factors from a standard product does not change the group. -/
theorem standardZModProduct_mulEquiv_filter_ne_one (ns : List ℕ) :
    Nonempty (standardZModProduct ns ≃*
      standardZModProduct (ns.filter fun n => decide (n ≠ 1))) := by
  rcases listedZModProduct_mulEquiv_filter_ne_one ns with ⟨eListed⟩
  exact ⟨(listedZModProduct_mulEquiv_standardZModProduct ns).symm.trans
    (eListed.trans
      (listedZModProduct_mulEquiv_standardZModProduct
        (ns.filter fun n => decide (n ≠ 1))))⟩

/-- Removing the raw combiner's padding `1`s does not change the standard product. -/
theorem standardZModProduct_mulEquiv_invariantFactorsOfPrimaryComponentsRaw
    (components : List (List ℕ)) :
    Nonempty (standardZModProduct (invariantFactorsOfPrimaryComponentsRaw components) ≃*
      standardZModProduct (invariantFactorsOfPrimaryComponents components)) := by
  simpa [invariantFactorsOfPrimaryComponents] using
    standardZModProduct_mulEquiv_filter_ne_one
      (invariantFactorsOfPrimaryComponentsRaw components)

/-- Columnwise CRT for two equal-length uniform listed products. -/
theorem listedZModProduct_prodMulEquiv_zipWith :
    ∀ (xs ys : List ℕ), List.Forall₂ Nat.Coprime xs ys →
      Nonempty (listedZModProduct xs × listedZModProduct ys ≃*
        listedZModProduct (List.zipWith (fun m n => m * n) xs ys))
  | [], [], _ => by
      exact ⟨
        { toFun := fun _ => 1
          invFun := fun _ => (1, 1)
          left_inv := by
            intro x
            cases x with
            | mk a b =>
                exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
          right_inv := by
            intro x
            change (1 : Multiplicative (ZMod 1)) = x
            exact Subsingleton.elim _ _
          map_mul' := by
            intro _ _
            change (1 : Multiplicative (ZMod 1)) = 1 * 1
            exact Subsingleton.elim _ _ }⟩
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
      cases h with
      | cons hxy htail =>
          rcases listedZModProduct_prodMulEquiv_zipWith xs ys htail with ⟨eTail⟩
          let eHead := multiplicativeZModMulEquivProd x y hxy
          exact ⟨
            { toFun := fun z => (eHead.symm (z.1.1, z.2.1), eTail (z.1.2, z.2.2))
              invFun := fun w =>
                let headPair := eHead w.1
                let tailPair := eTail.symm w.2
                ((headPair.1, tailPair.1), (headPair.2, tailPair.2))
              left_inv := by
                intro z
                rcases z with ⟨⟨zxh, zxt⟩, ⟨zyh, zyt⟩⟩
                simp [eHead]
              right_inv := by
                intro w
                rcases w with ⟨wh, wt⟩
                simp [eHead]
              map_mul' := by
                intro z w
                rcases z with ⟨⟨zxh, zxt⟩, ⟨zyh, zyt⟩⟩
                rcases w with ⟨⟨wxh, wxt⟩, ⟨wyh, wyt⟩⟩
                exact Prod.ext
                  (eHead.symm.map_mul (zxh, zyh) (wxh, wyh))
                  (eTail.map_mul (zxt, zyt) (wxt, wyt)) }⟩

/-- Reindex a dependent `Pi` product of multiplicative structures along an index
equivalence. -/
noncomputable def piMulEquivCongrLeft {α β : Type*} (A : β → Type*) [∀ b, Mul (A b)]
    (e : α ≃ β) :
    ((a : α) → A (e a)) ≃* ((b : β) → A b) where
  toEquiv := Equiv.piCongrLeft A e
  map_mul' f g := by
    funext b
    rcases e.surjective b with ⟨a, rfl⟩
    simp [Equiv.piCongrLeft_apply_apply]

/-- A `Fin n`-indexed product of cyclic factors as the corresponding uniform
listed product. -/
noncomputable def finPiMulEquivListedZModProduct :
    (n : ℕ) → (orders : Fin n → ℕ) →
      ((i : Fin n) → Multiplicative (ZMod (orders i))) ≃*
        listedZModProduct (List.ofFn orders)
  | 0, orders => by
      rw [List.ofFn_zero]
      refine
        { toFun := fun _ => 1
          invFun := fun _ i => Fin.elim0 i
          left_inv := ?_
          right_inv := ?_
          map_mul' := ?_ }
      · intro f
        funext i
        exact Fin.elim0 i
      · intro x
        exact Subsingleton.elim _ _
      · intro f g
        rfl
  | n + 1, orders => by
      rw [List.ofFn_succ]
      let eTail := finPiMulEquivListedZModProduct n (fun i => orders i.succ)
      refine
        { toFun := fun f => (f 0, eTail fun i => f i.succ)
          invFun := fun x i => Fin.cases x.1 (fun j => eTail.symm x.2 j) i
          left_inv := ?_
          right_inv := ?_
          map_mul' := ?_ }
      · intro f
        funext i
        cases i using Fin.cases
        · rfl
        · exact congrFun (eTail.left_inv (fun i => f i.succ)) _
      · intro x
        cases x with
        | mk a b =>
            exact Prod.ext rfl (eTail.right_inv b)
      · intro f g
        ext
        · rfl
        · exact eTail.map_mul (fun i => f i.succ) (fun i => g i.succ)

/-- Orders in the fixed-prime positive-exponent row, in the `Fintype`
enumeration order. -/
noncomputable def positiveExponentRowOrdersOfDecomposition {ι : Type*} [Fintype ι]
    (n : ι → ℕ) (p : ℕ) : List ℕ :=
  List.ofFn fun j : Fin (Nat.card {i : ι // 0 < primeMultiplicity p (n i)}) =>
    let i := (Finite.equivFin {i : ι // 0 < primeMultiplicity p (n i)}).symm j
    p ^ primeMultiplicity p (n i.1)

/-- The canonical finite equivalence enumeration is permutation-equivalent to
`Finset.univ.toList`. -/
theorem ofFn_finiteEquivFin_symm_perm_univ_toList (α : Type*) [Fintype α] :
    (List.ofFn fun j : Fin (Nat.card α) => (Finite.equivFin α).symm j).Perm
      (Finset.univ : Finset α).toList := by
  classical
  rw [List.perm_ext_iff_of_nodup]
  · intro a
    rw [List.mem_ofFn, Finset.mem_toList]
    constructor
    · intro _
      exact Finset.mem_univ a
    · intro _
      exact ⟨Finite.equivFin α a, by simp⟩
  · exact List.nodup_ofFn_ofInjective (Finite.equivFin α).symm.injective
  · exact Finset.nodup_toList (Finset.univ : Finset α)

/-- The canonical row-order list is permutation-equivalent to the subtype-univ
row list. -/
theorem positiveExponentRowOrders_perm_subtypeUniv
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (p : ℕ) :
    (positiveExponentRowOrdersOfDecomposition n p).Perm
      ((Finset.univ : Finset {i : ι // 0 < primeMultiplicity p (n i)}).toList.map fun i =>
        p ^ primeMultiplicity p (n i.1)) := by
  unfold positiveExponentRowOrdersOfDecomposition
  simpa [List.map_ofFn, Function.comp] using
    ((ofFn_finiteEquivFin_symm_perm_univ_toList
      {i : ι // 0 < primeMultiplicity p (n i)}).map fun i =>
        p ^ primeMultiplicity p (n i.1))

/-- Move a `map` past a `filter` when the predicate is applied after another
map. -/
theorem map_filter_map_eq_filter_map_map {α β γ : Type*} (l : List α)
    (f : α → β) (g : β → γ) (p : β → Bool) :
    (l.filter (fun a => p (f a))).map (fun a => g (f a)) =
      ((l.map f).filter p).map g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : p (f a) = true
      · simp [h, ih]
      · simp [h, ih]

/-- The list of values of a subtype-univ finset permutes the filtered base-univ
list. -/
theorem subtypeUniv_toList_map_val_perm_filter_univ
    {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P] :
    ((Finset.univ : Finset {a : α // P a}).toList.map fun a => a.1).Perm
      ((Finset.univ : Finset α).toList.filter fun a => decide (P a)) := by
  rw [List.perm_ext_iff_of_nodup]
  · intro a
    rw [List.mem_map, List.mem_filter, Finset.mem_toList]
    constructor
    · intro h
      rcases h with ⟨x, _, rfl⟩
      exact ⟨Finset.mem_univ x.1, by simpa using x.2⟩
    · intro h
      exact ⟨⟨a, of_decide_eq_true h.2⟩, by simp, rfl⟩
  · exact (Finset.nodup_toList (Finset.univ : Finset {a : α // P a})).map
      Subtype.val_injective
  · exact List.Nodup.filter _ (Finset.nodup_toList (Finset.univ : Finset α))

/-- An arbitrary finite product of cyclic prime-power factors is equivalent to
the uniform listed product over the corresponding enumerated order list. -/
theorem positiveExponentRow_mulEquiv_listedOrderList
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (p : ℕ) :
    Nonempty (((i : {i : ι // 0 < primeMultiplicity p (n i)}) →
      Multiplicative (ZMod (p ^ primeMultiplicity p (n i.1)))) ≃*
        listedZModProduct (positiveExponentRowOrdersOfDecomposition n p)) := by
  let α := {i : ι // 0 < primeMultiplicity p (n i)}
  let eIndex : Fin (Nat.card α) ≃ α := (Finite.equivFin α).symm
  let A : α → Type := fun i => Multiplicative (ZMod (p ^ primeMultiplicity p (n i.1)))
  let orders : Fin (Nat.card α) → ℕ := fun j => p ^ primeMultiplicity p (n (eIndex j).1)
  let eReindex : ((i : α) → A i) ≃* ((j : Fin (Nat.card α)) → A (eIndex j)) :=
    (piMulEquivCongrLeft A eIndex).symm
  exact ⟨eReindex.trans (finPiMulEquivListedZModProduct (Nat.card α) orders)⟩

/-- An arbitrary finite product of cyclic prime-power factors is equivalent to
this repo's recursive standard product over the corresponding enumerated order
list. -/
theorem positiveExponentRow_mulEquiv_orderList
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (p : ℕ) :
    Nonempty (((i : {i : ι // 0 < primeMultiplicity p (n i)}) →
      Multiplicative (ZMod (p ^ primeMultiplicity p (n i.1)))) ≃*
        standardZModProduct (positiveExponentRowOrdersOfDecomposition n p)) := by
  rcases positiveExponentRow_mulEquiv_listedOrderList n p with ⟨eListed⟩
  exact ⟨eListed.trans
    (listedZModProduct_mulEquiv_standardZModProduct (positiveExponentRowOrdersOfDecomposition n p))⟩

/-- The subtype-univ positive-exponent row is permutation-equivalent to filtering
the decomposition exponent list and mapping exponents to prime powers. -/
theorem positiveExponentRowSubtypeUniv_perm_filteredExponents
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (p : ℕ) :
    (((Finset.univ : Finset {i : ι // 0 < primeMultiplicity p (n i)}).toList.map fun i =>
        p ^ primeMultiplicity p (n i.1))).Perm
      ((((primaryExponentsOfDecomposition n p).filter fun e => decide (0 < e)).map fun e =>
        p ^ e)) := by
  unfold primaryExponentsOfDecomposition
  rw [← map_filter_map_eq_filter_map_map]
  simpa [List.map_map, Function.comp] using
    ((subtypeUniv_toList_map_val_perm_filter_univ
      (P := fun i : ι => 0 < primeMultiplicity p (n i))).map fun i =>
        p ^ primeMultiplicity p (n i))

/-- Members of `positiveIndices n` are exactly positive naturals at most `n`. -/
theorem mem_positiveIndices_iff {k n : ℕ} :
    k ∈ positiveIndices n ↔ 0 < k ∧ k ≤ n := by
  unfold positiveIndices
  constructor
  · intro hk
    rcases List.mem_map.1 hk with ⟨j, hj, rfl⟩
    exact ⟨Nat.succ_pos j, Nat.succ_le_of_lt (by simpa using hj)⟩
  · intro hk
    rcases hk with ⟨hk0, hkn⟩
    refine List.mem_map.2 ⟨k - 1, ?_, ?_⟩
    · simpa using (show k - 1 ∈ List.range n from by
        simp
        omega)
    · exact Nat.succ_pred_eq_of_pos hk0

/-- `positiveIndices` has no duplicate entries. -/
theorem positiveIndices_nodup (n : ℕ) : (positiveIndices n).Nodup := by
  unfold positiveIndices
  exact (List.nodup_range (n := n)).map_on (by
    intro x _ y _ hxy
    exact Nat.succ.inj hxy)

/-- Natural-number lists permute with their duplicate-free count expansion. -/
theorem dedup_flatMap_replicate_count_perm_nat (l : List ℕ) :
    (l.dedup.flatMap fun a => List.replicate (List.count a l) a).Perm l := by
  rw [List.perm_iff_count]
  intro a
  rw [List.count_flatMap]
  have hsum := List.sum_map_count_dedup_filter_eq_countP (p := fun x : ℕ => x == a) l
  rw [List.count_eq_countP, ← hsum]
  clear hsum
  induction l.dedup with
  | nil => simp
  | cons b bs ih =>
      by_cases hba : b = a
      · subst b
        simp [List.countP_replicate, List.count_eq_countP, Function.comp_def]
        simpa [List.count_eq_countP, List.countP_replicate, Function.comp_def] using ih
      · simp [hba, List.countP_replicate, List.count_eq_countP, Function.comp_def]
        simpa [List.count_eq_countP, List.countP_replicate, Function.comp_def] using ih

/-- Removing keys whose fiber is empty does not change `flatMap`. -/
theorem flatMap_eq_filter_flatMap_of_eq_nil {α β : Type*} (keys : List α)
    (P : α → Prop) [DecidablePred P] (f : α → List β)
    (hzero : ∀ a ∈ keys, ¬ P a → f a = []) :
    keys.flatMap f = (keys.filter fun a => decide (P a)).flatMap f := by
  induction keys with
  | nil => rfl
  | cons a keys ih =>
      by_cases ha : P a
      · simp [ha, ih (by
          intro b hb hPb
          exact hzero b (List.mem_cons_of_mem a hb) hPb)]
      · simp [ha, hzero a (by simp) ha, ih (by
          intro b hb hPb
          exact hzero b (List.mem_cons_of_mem a hb) hPb)]

/-- A duplicate-free complete key list expands a list by element counts. -/
theorem keys_flatMap_replicate_count_perm (keys l : List ℕ) (hkeys : keys.Nodup)
    (hcomplete : ∀ a, a ∈ l → a ∈ keys) :
    (keys.flatMap fun a => List.replicate (List.count a l) a).Perm l := by
  rw [flatMap_eq_filter_flatMap_of_eq_nil keys (fun a => a ∈ l)]
  · have hfilter : (keys.filter fun a => decide (a ∈ l)).Perm l.dedup := by
      rw [List.perm_ext_iff_of_nodup]
      · intro a
        rw [List.mem_filter, List.mem_dedup]
        constructor
        · intro h
          exact of_decide_eq_true h.2
        · intro ha
          exact ⟨hcomplete a ha, by simp [ha]⟩
      · exact hkeys.filter _
      · exact List.nodup_dedup l
    exact (hfilter.flatMap_right fun a => List.replicate (List.count a l) a).trans
      (dedup_flatMap_replicate_count_perm_nat l)
  · intro a _ ha
    rw [List.count_eq_zero_of_not_mem ha]
    rfl

/-- Positive bounded exponents can be regrouped by exact exponent. -/
theorem filteredPositive_perm_groupedByValue (bound : ℕ) (exps : List ℕ)
    (hbound : ∀ e ∈ exps, e ≤ bound) :
    (exps.filter fun e => decide (0 < e)).Perm
      ((positiveIndices bound).flatMap fun k => List.replicate (exponentCountEq exps k) k) := by
  let positives := exps.filter fun e => decide (0 < e)
  have hcomplete : ∀ a, a ∈ positives → a ∈ positiveIndices bound := by
    intro a ha
    have ha' := ha
    unfold positives at ha'
    rw [List.mem_filter] at ha'
    exact mem_positiveIndices_iff.2 ⟨of_decide_eq_true ha'.2, hbound a ha'.1⟩
  have hkeys := keys_flatMap_replicate_count_perm (positiveIndices bound) positives
    (positiveIndices_nodup bound) hcomplete
  have hcount : ∀ k ∈ positiveIndices bound, List.count k positives = exponentCountEq exps k := by
    intro k hk
    have hkpos : 0 < k := (mem_positiveIndices_iff.1 hk).1
    have hfilterLen :
        (List.filter (fun a => a == k && decide (0 < a)) exps).length =
          (List.filter (fun e => decide (e = k)) exps).length := by
      congr 1
      apply List.filter_congr
      intro a _
      by_cases hak : a = k
      · subst a
        simp [hkpos]
      · simp [hak]
    simpa [positives, exponentCountEq, List.count_eq_countP, List.countP_eq_length_filter]
      using hfilterLen
  have hflat :
      ((positiveIndices bound).flatMap fun k => List.replicate (List.count k positives) k) =
        ((positiveIndices bound).flatMap fun k =>
          List.replicate (exponentCountEq exps k) k) := by
    apply List.flatMap_congr
    intro k hk
    rw [hcount k hk]
  rw [← hflat]
  exact hkeys.symm

/-- Local exponents divide the global product exponent. -/
theorem primaryExponent_le_primeMultiplicity_product
    {ι : Type*} [Fintype ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ} (hN : N = ∏ i, n i) (p : ℕ) (i : ι) :
    primeMultiplicity p (n i) ≤ primeMultiplicity p N := by
  have hNne : N ≠ 0 := by
    rw [hN]
    exact Finset.prod_ne_zero_iff.mpr (by
      intro j _
      exact hn j)
  have hdvd : n i ∣ N := by
    rw [hN]
    exact Finset.dvd_prod_of_mem (fun j => n j) (Finset.mem_univ i)
  have hfac : (n i).factorization ≤ N.factorization :=
    (Nat.factorization_le_iff_dvd (hn i) hNne).mpr hdvd
  unfold primeMultiplicity
  rw [Nat.primeFactorsList_count_eq, Nat.primeFactorsList_count_eq]
  exact hfac p

/-- Primary exponents from a decomposition are bounded by the corresponding global exponent. -/
theorem primaryExponentsOfDecomposition_le_primeMultiplicity_product
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ} (hN : N = ∏ i, n i) (p : ℕ) :
    ∀ e ∈ primaryExponentsOfDecomposition n p, e ≤ primeMultiplicity p N := by
  intro e he
  unfold primaryExponentsOfDecomposition at he
  rw [List.mem_map] at he
  rcases he with ⟨i, _, rfl⟩
  exact primaryExponent_le_primeMultiplicity_product n hn hN p i

/-- Filtering positive local exponents and mapping to prime powers is
permutation-equivalent to the primary row grouped by exact exponent
multiplicity. -/
theorem filteredPrimaryExponentPowers_perm_primaryComponentRow
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ} (hN : N = ∏ i, n i) (p : {p // p ∈ distinctPrimeFactors N}) :
    ((((primaryExponentsOfDecomposition n p.1).filter fun e => decide (0 < e)).map fun e =>
      p.1 ^ e)).Perm (primaryComponentRowOfDecomposition n N p.1) := by
  have hgroup := filteredPositive_perm_groupedByValue (primeMultiplicity p.1 N)
    (primaryExponentsOfDecomposition n p.1)
    (primaryExponentsOfDecomposition_le_primeMultiplicity_product n hn hN p.1)
  simpa [primaryComponentRowOfDecomposition, List.map_flatMap] using
    (hgroup.map fun e => p.1 ^ e)

/-- The fixed-prime positive-exponent row order list is a permutation of the
primary row listed by exponent multiplicity. -/
theorem positiveExponentRowOrders_perm_primaryComponentRow
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ} (hN : N = ∏ i, n i) (p : {p // p ∈ distinctPrimeFactors N}) :
    (positiveExponentRowOrdersOfDecomposition n p.1).Perm
      (primaryComponentRowOfDecomposition n N p.1) := by
  exact (positiveExponentRowOrders_perm_subtypeUniv n p.1).trans
    ((positiveExponentRowSubtypeUniv_perm_filteredExponents n p.1).trans
      (filteredPrimaryExponentPowers_perm_primaryComponentRow n hn hN p))

/-- The fixed-prime positive-exponent row product is equivalent to the primary
row product listed by exponent multiplicity. -/
theorem positiveExponentRowOrderList_mulEquiv_primaryComponentRow
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ} (hN : N = ∏ i, n i) (p : {p // p ∈ distinctPrimeFactors N}) :
    Nonempty (standardZModProduct (positiveExponentRowOrdersOfDecomposition n p.1) ≃*
      standardZModProduct (primaryComponentRowOfDecomposition n N p.1)) := by
  rcases listedZModProduct_mulEquiv_of_perm
      (positiveExponentRowOrders_perm_primaryComponentRow n hn hN p) with
    ⟨eListed⟩
  exact ⟨(listedZModProduct_mulEquiv_standardZModProduct
      (positiveExponentRowOrdersOfDecomposition n p.1)).symm.trans
    (eListed.trans
      (listedZModProduct_mulEquiv_standardZModProduct
        (primaryComponentRowOfDecomposition n N p.1)))⟩

/-- Rowwise normalization for one fixed global prime. -/
theorem positiveExponentRow_mulEquiv_primaryComponentRow
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ}
    (hN : N = ∏ i, n i) (p : {p // p ∈ distinctPrimeFactors N}) :
    Nonempty (((i : {i : ι // 0 < primeMultiplicity p.1 (n i)}) →
      Multiplicative (ZMod (p.1 ^ primeMultiplicity p.1 (n i.1)))) ≃*
        standardZModProduct (primaryComponentRowOfDecomposition n N p.1)) := by
  rcases positiveExponentRow_mulEquiv_orderList n p.1 with ⟨eOrder⟩
  rcases positiveExponentRowOrderList_mulEquiv_primaryComponentRow n hn hN p with ⟨eRow⟩
  exact ⟨eOrder.trans eRow⟩

/-- Rowwise normalization to the standard primary-component row products. -/
theorem positiveExponentRows_mulEquiv_primaryComponentRows
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ}
    (hN : N = ∏ i, n i) :
    Nonempty (((p : {p // p ∈ distinctPrimeFactors N}) →
      (i : {i : ι // 0 < primeMultiplicity p.1 (n i)}) →
        Multiplicative (ZMod (p.1 ^ primeMultiplicity p.1 (n i.1)))) ≃*
          ((p : {p // p ∈ distinctPrimeFactors N}) →
            standardZModProduct (primaryComponentRowOfDecomposition n N p.1))) := by
  classical
  let e := fun p => Classical.choice (positiveExponentRow_mulEquiv_primaryComponentRow n hn hN p)
  exact ⟨MulEquiv.piCongrRight e⟩

/-- Combine standard primary-component rows into the raw columnwise product
before deleting padding `1`s. -/
theorem primaryComponentRows_mulEquiv_standardZModProduct_decompositionPrimaryComponentsRaw
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ}
    (hN : N = ∏ i, n i) :
    Nonempty (((p : {p // p ∈ distinctPrimeFactors N}) →
      standardZModProduct (primaryComponentRowOfDecomposition n N p.1)) ≃*
        standardZModProduct
          (invariantFactorsOfPrimaryComponentsRaw (primaryComponentRowsOfDecomposition n N))) := by
  -- Remaining raw columnwise normalization: align each primary row by left
  -- padding and combine columns via CRT across pairwise-coprime prime powers.
  sorry

/-- Combine standard primary-component rows into the columnwise invariant-factor
standard product. -/
theorem primaryComponentRows_mulEquiv_standardZModProduct_decompositionPrimaryComponents
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ}
    (hN : N = ∏ i, n i) :
    Nonempty (((p : {p // p ∈ distinctPrimeFactors N}) →
      standardZModProduct (primaryComponentRowOfDecomposition n N p.1)) ≃*
        standardZModProduct
          (invariantFactorsOfPrimaryComponents (primaryComponentRowsOfDecomposition n N))) := by
  rcases primaryComponentRows_mulEquiv_standardZModProduct_decompositionPrimaryComponentsRaw
      n hn hN with
    ⟨eRaw⟩
  rcases standardZModProduct_mulEquiv_invariantFactorsOfPrimaryComponentsRaw
      (primaryComponentRowsOfDecomposition n N) with
    ⟨eFilter⟩
  exact ⟨eRaw.trans eFilter⟩

/-- The remaining positive-exponent row regrouping step.  Its source is already
indexed by global prime and by precisely those cyclic factors with nonzero
`p`-exponent. -/
theorem positiveExponentRows_mulEquiv_standardZModProduct_decompositionPrimaryComponents
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ}
    (hN : N = ∏ i, n i) :
    Nonempty (((p : {p // p ∈ distinctPrimeFactors N}) →
      (i : {i : ι // 0 < primeMultiplicity p.1 (n i)}) →
        Multiplicative (ZMod (p.1 ^ primeMultiplicity p.1 (n i.1)))) ≃*
          standardZModProduct
            (invariantFactorsOfPrimaryComponents
              ((distinctPrimeFactors N).map fun p =>
                (positiveIndices (primeMultiplicity p N)).flatMap fun k =>
                  List.replicate (exponentCountEq (primaryExponentsOfDecomposition n p) k)
                    (p ^ k)))) := by
  rcases positiveExponentRows_mulEquiv_primaryComponentRows n hn hN with ⟨eRows⟩
  rcases primaryComponentRows_mulEquiv_standardZModProduct_decompositionPrimaryComponents
      n hn hN with
    ⟨eCombine⟩
  simpa [primaryComponentRowsOfDecomposition, primaryComponentRowOfDecomposition] using
    (show Nonempty (((p : {p // p ∈ distinctPrimeFactors N}) →
      (i : {i : ι // 0 < primeMultiplicity p.1 (n i)}) →
        Multiplicative (ZMod (p.1 ^ primeMultiplicity p.1 (n i.1)))) ≃*
          standardZModProduct
            (invariantFactorsOfPrimaryComponents (primaryComponentRowsOfDecomposition n N))) from
      ⟨eRows.trans eCombine⟩)

/-- The remaining rowwise global-prime regrouping step: for each global prime,
sort the nonzero local primary powers into exponent-count order, then combine
the prime-primary rows columnwise into invariant factors. -/
theorem globalPrimeRows_mulEquiv_standardZModProduct_decompositionPrimaryComponents
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ}
    (hN : N = ∏ i, n i) :
    Nonempty (((p : {p // p ∈ distinctPrimeFactors N}) →
      (i : {i : ι // p.1 ∈ distinctPrimeFactors (n i)}) →
        Multiplicative (ZMod (p.1 ^ primeMultiplicity p.1 (n i.1)))) ≃*
          standardZModProduct
            (invariantFactorsOfPrimaryComponents
              ((distinctPrimeFactors N).map fun p =>
                (positiveIndices (primeMultiplicity p N)).flatMap fun k =>
                  List.replicate (exponentCountEq (primaryExponentsOfDecomposition n p) k)
                    (p ^ k)))) := by
  rcases positiveExponentRows_mulEquiv_standardZModProduct_decompositionPrimaryComponents
      n hn hN with
    ⟨ePositiveRows⟩
  exact ⟨(globalPrimeRows_mulEquiv_positiveExponentRows n).trans ePositiveRows⟩

/-- The remaining global-prime regrouping step: after CRT splitting and
local-to-global reindexing, group equal-prime primary cyclic factors and turn the
columnwise invariant factors into the recursive standard product target. -/
theorem globalPrimePrimaryProduct_mulEquiv_standardZModProduct_decompositionPrimaryComponents
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, n i ≠ 0)
    {N : ℕ}
    (hN : N = ∏ i, n i) :
    Nonempty (((x : Sigma fun p : {p // p ∈ distinctPrimeFactors N} =>
        {i : ι // p.1 ∈ distinctPrimeFactors (n i)}) →
      Multiplicative (ZMod (x.1.1 ^ primeMultiplicity x.1.1 (n x.2.1)))) ≃*
        standardZModProduct
          (invariantFactorsOfPrimaryComponents
            ((distinctPrimeFactors N).map fun p =>
              (positiveIndices (primeMultiplicity p N)).flatMap fun k =>
                List.replicate (exponentCountEq (primaryExponentsOfDecomposition n p) k)
                  (p ^ k)))) := by
  rcases globalPrimeRows_mulEquiv_standardZModProduct_decompositionPrimaryComponents
      n hn hN with
    ⟨eRows⟩
  exact ⟨(globalPrimeSigma_mulEquiv_pi n).trans eRows⟩

/-- The remaining structural normalization theorem for cyclic product
decompositions.

It converts mathlib's indexed cyclic product into the repo's recursive standard
product attached to the invariant factors obtained by grouping the same cyclic
orders into primary components and applying the columnwise invariant-factor
combiner. -/
theorem cyclicProduct_mulEquiv_standardZModProduct_decompositionPrimaryComponents_of_prod_orders
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, 1 < n i)
    {N : ℕ}
    (hN : N = ∏ i, n i) :
    Nonempty (((i : ι) → Multiplicative (ZMod (n i))) ≃*
      standardZModProduct
        (invariantFactorsOfPrimaryComponents
          ((distinctPrimeFactors N).map fun p =>
            (positiveIndices (primeMultiplicity p N)).flatMap fun k =>
              List.replicate (exponentCountEq (primaryExponentsOfDecomposition n p) k)
                (p ^ k)))) := by
  have hn0 : ∀ i, n i ≠ 0 := fun i => Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hn i))
  rcases globalPrimePrimaryProduct_mulEquiv_standardZModProduct_decompositionPrimaryComponents
      n hn0 hN with
    ⟨eGlobal⟩
  exact
    ⟨(cyclicProduct_mulEquiv_primaryPowerMatrix n hn0).trans
      ((primaryPowerMatrix_mulEquiv_sigma n).trans
        ((primaryPowerSigmaLocal_mulEquiv_globalPrime n hn0 hN).trans eGlobal))⟩

/-- Version of
`cyclicProduct_mulEquiv_standardZModProduct_decompositionPrimaryComponents_of_prod_orders`
whose cardinality hypothesis is phrased as `Nat.card` of the cyclic product. -/
theorem cyclicProduct_mulEquiv_standardZModProduct_decompositionPrimaryComponents
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℕ) (hn : ∀ i, 1 < n i)
    {N : ℕ}
    (hN : N = Nat.card ((i : ι) → Multiplicative (ZMod (n i)))) :
    Nonempty (((i : ι) → Multiplicative (ZMod (n i))) ≃*
      standardZModProduct
        (invariantFactorsOfPrimaryComponents
          ((distinctPrimeFactors N).map fun p =>
            (positiveIndices (primeMultiplicity p N)).flatMap fun k =>
              List.replicate (exponentCountEq (primaryExponentsOfDecomposition n p) k)
                (p ^ k)))) := by
  apply cyclicProduct_mulEquiv_standardZModProduct_decompositionPrimaryComponents_of_prod_orders
    n hn
  exact hN.trans (natCard_cyclicProduct_eq_prod_orders n)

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
    ⟨ι, hι, n, hn, hstructure⟩
  letI : Fintype ι := hι
  have hn_ne_zero : ∀ i, n i ≠ 0 := fun i => ne_of_gt (lt_trans Nat.zero_lt_one (hn i))
  have hprimary : ∀ p, p.Prime →
      primaryInvariantPowersOfMulTable table.elems table.tableOne table.tableMul p =
        (positiveIndices (primeMultiplicity p table.elems.length)).flatMap fun k =>
          List.replicate (exponentCountEq (primaryExponentsOfDecomposition n p) k) (p ^ k) := by
    intro p hp
    apply primaryInvariantPowersOfValidTable_eq_countEq_of_killedCardProfile
    intro k
    unfold ValidMulTable.killedCard
    exact killedCardRank_eq_primaryRankAtLeastOfDecomposition
      (G := G) (n := n) hn_ne_zero hstructure hp k
  have hFactors :
      table.invariantFactors =
        invariantFactorsOfPrimaryComponents
          ((distinctPrimeFactors table.elems.length).map fun p =>
            (positiveIndices (primeMultiplicity p table.elems.length)).flatMap fun k =>
              List.replicate (exponentCountEq (primaryExponentsOfDecomposition n p) k)
                (p ^ k)) :=
    invariantFactorsOfValidTable_eq_decompositionPrimaryComponents table hn_ne_zero hstructure
  rcases hstructure with ⟨eDecomp⟩
  have hTableLength : table.elems.length = Fintype.card G := by
    have hcard : table.elems.toFinset.card = table.elems.length :=
      List.toFinset_card_of_nodup table.elems_nodup
    have hfinset : table.elems.toFinset = (Finset.univ : Finset G) := by
      ext x
      simp [table.elems_complete x]
    calc
      table.elems.length = table.elems.toFinset.card := hcard.symm
      _ = Fintype.card G := by rw [hfinset, Finset.card_univ]
  have hProductCard :
      table.elems.length = Nat.card ((i : ι) → Multiplicative (ZMod (n i))) := by
    calc
      table.elems.length = Fintype.card G := hTableLength
      _ = Nat.card G := (Nat.card_eq_fintype_card (α := G)).symm
      _ = Nat.card ((i : ι) → Multiplicative (ZMod (n i))) :=
        Nat.card_congr eDecomp.toEquiv
  rcases cyclicProduct_mulEquiv_standardZModProduct_decompositionPrimaryComponents
      n hn hProductCard with ⟨eNormalize⟩
  rw [hFactors]
  exact ⟨eDecomp.trans eNormalize⟩
  -- Remaining mathematical step: prove that the killed-count output agrees with
  -- the invariant-factor decomposition supplied by the finite abelian group
  -- structure theorem. The local facts `hprimary` and `hFactors` are now the
  -- precise bridge from that decomposition's killed profile to each executable
  -- primary component and to the combined invariant-factor list.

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
