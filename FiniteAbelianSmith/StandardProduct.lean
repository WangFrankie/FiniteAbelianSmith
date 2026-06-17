/-
Copyright (c) 2026 Frankie Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Frankie Wang
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Standard Products for Finite Abelian Groups

This file contains the standard target type used by the table classifier: a
human-readable product of multiplicative `ZMod` factors indexed by an
invariant-factor list.

## Main definitions

* `StandardGroupIsoType`: a computable description of a finite abelian group.
* `isInvariantFactorList`: executable invariant-factor normal-form check.
* `standardZModProduct`: the concrete multiplicative product target.
* `standardZModProductElems`: enumeration of the standard target.
* `standardZModProductCoords`: coordinates for standard target elements.
* `StandardZModProductMulEquivCertificate`: certificate boundary for bundled
  multiplicative equivalences.
-/

namespace FiniteAbelianSmith

/-- Mathlib's finite abelian group classification theorem, in the multiplicative
shape used as the semantic baseline for this package's executable table
classifier. -/
theorem mathlibFiniteAbelianProductDecomposition (G : Type*) [CommGroup G] [Finite G] :
    ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℕ),
      (∀ i, 1 < n i) ∧ Nonempty (G ≃* ((i : ι) → Multiplicative (ZMod (n i)))) :=
  CommGroup.equiv_prod_multiplicative_zmod_of_finite G

/-- A computable, human-readable description of a finite abelian group as a
product of cyclic groups.

`product []` denotes the trivial group.  `product [n₁, ..., nᵣ]` denotes the
finite abelian group `ZMod n₁ × ... × ZMod nᵣ`, written multiplicatively.  For
classifier output, the factors are expected to be in invariant-factor form:
each entry is greater than one and divides the next.

`unknown card` is reserved for invalid or currently unsupported input tables. -/
inductive StandardGroupIsoType where
  | product : List ℕ → StandardGroupIsoType
  | unknown : ℕ → StandardGroupIsoType
deriving DecidableEq, Repr

/-- Check that adjacent entries divide from left to right. -/
def invariantFactorsDivideSuccessively : List ℕ → Bool
  | [] => true
  | _ :: [] => true
  | n :: m :: ns => decide (n ∣ m) && invariantFactorsDivideSuccessively (m :: ns)

/-- Check that a list is in invariant-factor normal form: all factors are greater
than one and each factor divides the next. -/
def isInvariantFactorList (ns : List ℕ) : Bool :=
  ns.all (fun n => decide (1 < n)) && invariantFactorsDivideSuccessively ns

/-- The executable adjacent-divisibility check gives an `IsChain` proof. -/
theorem isChain_dvd_of_invariantFactorsDivideSuccessively :
    ∀ {ns : List ℕ}, invariantFactorsDivideSuccessively ns = true →
      List.IsChain (fun n m : ℕ => n ∣ m) ns
  | [], _ => List.IsChain.nil
  | n :: [], _ => List.IsChain.singleton n
  | n :: m :: ns, h => by
      have hsplit :
          decide (n ∣ m) = true ∧ invariantFactorsDivideSuccessively (m :: ns) = true := by
        simpa [invariantFactorsDivideSuccessively, Bool.and_eq_true] using h
      have hdiv : n ∣ m := of_decide_eq_true hsplit.1
      refine List.IsChain.cons (isChain_dvd_of_invariantFactorsDivideSuccessively hsplit.2) ?_
      intro y hy
      have hmy : m = y := by simpa using hy
      rw [← hmy]
      exact hdiv

/-- Entries of an invariant-factor list are greater than one. -/
theorem gt_one_of_isInvariantFactorList {ns : List ℕ}
    (h : isInvariantFactorList ns = true) :
    ∀ n ∈ ns, 1 < n := by
  have hsplit :
      ns.all (fun n => decide (1 < n)) = true ∧
        invariantFactorsDivideSuccessively ns = true := by
    simpa [isInvariantFactorList, Bool.and_eq_true] using h
  simpa [List.all_eq_true] using hsplit.1

/-- Entries of an invariant-factor list are positive. -/
theorem positive_of_isInvariantFactorList {ns : List ℕ}
    (h : isInvariantFactorList ns = true) :
    ∀ n ∈ ns, 0 < n := by
  intro n hn
  exact lt_trans Nat.zero_lt_one (gt_one_of_isInvariantFactorList h n hn)

/-- An invariant-factor list has the expected adjacent divisibility chain. -/
theorem isChain_dvd_of_isInvariantFactorList {ns : List ℕ}
    (h : isInvariantFactorList ns = true) :
    List.IsChain (fun n m : ℕ => n ∣ m) ns := by
  have hsplit :
      ns.all (fun n => decide (1 < n)) = true ∧
        invariantFactorsDivideSuccessively ns = true := by
    simpa [isInvariantFactorList, Bool.and_eq_true] using h
  exact isChain_dvd_of_invariantFactorsDivideSuccessively hsplit.2

/-- A divisibility chain satisfies the executable adjacent-divisibility check. -/
theorem invariantFactorsDivideSuccessively_of_isChain :
    ∀ {ns : List ℕ}, List.IsChain (fun n m : ℕ => n ∣ m) ns →
      invariantFactorsDivideSuccessively ns = true
  | [], _ => rfl
  | _ :: [], _ => rfl
  | n :: m :: ns, h => by
      cases h with
      | cons_cons hnm htail =>
          simp [invariantFactorsDivideSuccessively, hnm,
            invariantFactorsDivideSuccessively_of_isChain htail]


/-- Removing `1`s from a positive divisibility chain gives an executable
invariant-factor list. -/
theorem isInvariantFactorList_filter_ne_one_of_positive_isChain {ns : List ℕ}
    (hpos : ∀ n ∈ ns, 0 < n)
    (hchain : List.IsChain (fun n m : ℕ => n ∣ m) ns) :
    isInvariantFactorList (ns.filter fun n => decide (n ≠ 1)) = true := by
  let filtered := ns.filter fun n => decide (n ≠ 1)
  have hgt : ∀ n ∈ filtered, 1 < n := by
    intro n hn
    have hnmem : n ∈ ns := (List.mem_filter.mp hn).1
    have hnne : n ≠ 1 := of_decide_eq_true (List.mem_filter.mp hn).2
    have hnpos : 0 < n := hpos n hnmem
    omega
  have hall : filtered.all (fun n => decide (1 < n)) = true := by
    simpa [List.all_eq_true] using hgt
  have hchain_filter : List.IsChain (fun n m : ℕ => n ∣ m) filtered := by
    exact hchain.sublist List.filter_sublist
  have hdiv : invariantFactorsDivideSuccessively filtered = true :=
    invariantFactorsDivideSuccessively_of_isChain hchain_filter
  rw [isInvariantFactorList]
  change (filtered.all (fun n => decide (1 < n)) &&
      invariantFactorsDivideSuccessively filtered) = true
  simp [hall, hdiv]

/-- The conventional mathlib target group represented by an invariant-factor
list.

`standardZModProduct []` is the trivial group `Multiplicative (ZMod 1)`.
`standardZModProduct [n]` is definitionally `Multiplicative (ZMod n)`, while
`standardZModProduct [n₁, n₂]` is definitionally
`Multiplicative (ZMod n₁) × Multiplicative (ZMod n₂)`.

This deliberately differs from mathlib's general indexed product by
special-casing empty and singleton lists, so one-factor and two-factor outputs
print as the standard cyclic and binary product types. -/
@[reducible]
def standardZModProduct : List ℕ → Type
  | [] => Multiplicative (ZMod 1)
  | n :: [] => Multiplicative (ZMod n)
  | n :: m :: ns => Multiplicative (ZMod n) × standardZModProduct (m :: ns)

@[reducible]
private def standardZModProductCommGroup : (ns : List ℕ) → CommGroup (standardZModProduct ns)
  | [] => inferInstance
  | _ :: [] => inferInstance
  | _ :: m :: ns =>
      letI := standardZModProductCommGroup (m :: ns)
      inferInstance

instance instCommGroupStandardZModProduct (ns : List ℕ) : CommGroup (standardZModProduct ns) :=
  standardZModProductCommGroup ns

@[reducible]
private def standardZModProductDecidableEq :
    (ns : List ℕ) → DecidableEq (standardZModProduct ns)
  | [] => inferInstance
  | _ :: [] => inferInstance
  | _ :: m :: ns =>
      letI := standardZModProductDecidableEq (m :: ns)
      inferInstance

instance instDecidableEqStandardZModProduct (ns : List ℕ) :
    DecidableEq (standardZModProduct ns) :=
  standardZModProductDecidableEq ns

private def multiplicativeZModElems (n : ℕ) : List (Multiplicative (ZMod n)) :=
  (List.range n).map fun k => Multiplicative.ofAdd (k : ZMod n)

/-- Enumerate the standard invariant-factor product attached to `ns`.

For valid invariant-factor lists all entries are positive, and this is the
ordinary finite product enumeration in factor order.  The empty product is
represented by the one-element group `Multiplicative (ZMod 1)`. -/
def standardZModProductElems : (ns : List ℕ) → List (standardZModProduct ns)
  | [] => [1]
  | n :: [] => multiplicativeZModElems n
  | n :: m :: ns =>
      (multiplicativeZModElems n).flatMap fun x =>
        (standardZModProductElems (m :: ns)).map fun y => (x, y)

/-- The usual representatives enumerate `Multiplicative (ZMod n)` when `n` is
positive. -/
private theorem multiplicativeZModElems_complete {n : ℕ} (hn : 0 < n) :
    ∀ x : Multiplicative (ZMod n), x ∈ multiplicativeZModElems n := by
  intro x
  haveI : NeZero n := ⟨ne_of_gt hn⟩
  have hxAdd :
      Multiplicative.toAdd x ∈ (List.range n).flatMap fun k => [((k : ℕ) : ZMod n)] := by
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨ZMod.val (Multiplicative.toAdd x), ZMod.val_lt (Multiplicative.toAdd x), by
      rw [ZMod.natCast_zmod_val]⟩
  unfold multiplicativeZModElems
  exact List.mem_map.mpr ⟨Multiplicative.toAdd x, hxAdd, ofAdd_toAdd x⟩

/-- The standard invariant-factor product enumeration contains every target
element whenever all cyclic factors are positive. -/
theorem standardZModProductElems_complete :
    ∀ ns : List ℕ, (∀ n ∈ ns, 0 < n) →
      ∀ x : standardZModProduct ns, x ∈ standardZModProductElems ns
  | [], _, x => by
      change x ∈ ([1] : List (Multiplicative (ZMod 1)))
      exact List.mem_singleton.mpr (Subsingleton.elim x 1)
  | n :: [], hpos, x => by
      exact multiplicativeZModElems_complete (hpos n (by simp)) x
  | n :: m :: ns, hpos, x => by
      rw [standardZModProductElems]
      refine List.mem_flatMap.mpr ⟨x.1, ?_, ?_⟩
      · exact multiplicativeZModElems_complete (hpos n (by simp)) x.1
      · refine List.mem_map.mpr ⟨x.2, ?_, rfl⟩
        exact standardZModProductElems_complete (m :: ns)
          (fun k hk => hpos k (List.mem_cons_of_mem n hk)) x.2

/-- Read an element of the standard invariant-factor product as natural-number
coordinates, using the least representatives in each `ZMod` factor. -/
def standardZModProductCoords : (ns : List ℕ) → standardZModProduct ns → List ℕ
  | [], _ => []
  | _ :: [], x => [ZMod.val (Multiplicative.toAdd x)]
  | _ :: m :: ns, x =>
      ZMod.val (Multiplicative.toAdd x.1) :: standardZModProductCoords (m :: ns) x.2

/-- The coordinate list attached to the standard invariant-factor product
enumeration. -/
def standardZModProductCoordList (ns : List ℕ) : List (List ℕ) :=
  (standardZModProductElems ns).map (standardZModProductCoords ns)

/-- Build an element of the standard invariant-factor product from coordinates.

Missing coordinates are interpreted as zero, and extra coordinates are ignored.
For valid invariant-factor lists and in-range coordinates, this is the inverse
to `standardZModProductCoords`. -/
def standardZModProductOfCoords : (ns : List ℕ) → List ℕ → standardZModProduct ns
  | [], _ => 1
  | n :: [], [] => Multiplicative.ofAdd (0 : ZMod n)
  | n :: [], k :: _ => Multiplicative.ofAdd (k : ZMod n)
  | n :: m :: ns, [] =>
      (Multiplicative.ofAdd (0 : ZMod n), standardZModProductOfCoords (m :: ns) [])
  | n :: m :: ns, k :: ks =>
      (Multiplicative.ofAdd (k : ZMod n), standardZModProductOfCoords (m :: ns) ks)

/-- A reusable certificate that a multiplicative type is isomorphic to the
standard invariant-factor product attached to `ns`. -/
structure StandardZModProductMulEquivCertificate (G : Type*) [Mul G] (ns : List ℕ) where
  /-- Forward map into the standard invariant-factor product. -/
  toFun : G → standardZModProduct ns
  /-- Inverse map back to the original type. -/
  invFun : standardZModProduct ns → G
  /-- The inverse map is a left inverse to the forward map. -/
  left_inv : Function.LeftInverse invFun toFun
  /-- The inverse map is a right inverse to the forward map. -/
  right_inv : Function.RightInverse invFun toFun
  /-- The forward map preserves multiplication. -/
  map_mul' : ∀ x y, toFun (x * y) = toFun x * toFun y

namespace StandardZModProductMulEquivCertificate

/-- Turn a standard-product certificate into a bundled multiplicative equivalence. -/
def toMulEquiv {G : Type*} [Mul G] {ns : List ℕ}
    (cert : StandardZModProductMulEquivCertificate G ns) :
    G ≃* standardZModProduct ns where
  toFun := cert.toFun
  invFun := cert.invFun
  left_inv := cert.left_inv
  right_inv := cert.right_inv
  map_mul' := cert.map_mul'

end StandardZModProductMulEquivCertificate

namespace StandardGroupIsoType

/-- The mathlib group target represented by a standard type description. -/
def target : StandardGroupIsoType → Type
  | product ns => standardZModProduct ns
  | unknown _ => standardZModProduct []

@[reducible]
private def targetCommGroup : (T : StandardGroupIsoType) → CommGroup T.target
  | product ns => standardZModProductCommGroup ns
  | unknown _ => standardZModProductCommGroup []

instance instCommGroupTarget (T : StandardGroupIsoType) : CommGroup T.target :=
  targetCommGroup T

/-- Enumerate the concrete target group represented by a standard type
description. -/
def targetElems : (T : StandardGroupIsoType) → List T.target
  | product ns => standardZModProductElems ns
  | unknown _ => standardZModProductElems []

end StandardGroupIsoType

end FiniteAbelianSmith
