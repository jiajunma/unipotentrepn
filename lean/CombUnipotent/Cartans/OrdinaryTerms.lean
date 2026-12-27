import CombUnipotent.Cartans.EvenRefinement

/-! # The integral Cartan lists of the four ordinary series -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace IntegralTerms

variable {xs : DualPart} (i : Branch) (w : Signs)

def symplectic (h : DualOrbit xs (root .C)) (k : SourceIndex .C w) :
    Refinement (modelRow h i w k) :=
  (EvenSources.decompose (A := Bpart xs .C) rfl
    (inducing_inj _ _ k.1) (EvenSources.badC k.1)).val.product
      (Refinement.unchanged (rowOf (Gpart xs .C) (datum .C k.2.val)
        (inducing_inj _ _ k.2.val)))

def metaplectic (h : DualOrbit xs (root .M)) (k : SourceIndex .M w) :
    Refinement (modelRow h i w k) :=
  (Refinement.unchanged (rowOf (Bpart xs .M) (badSource .M k.1)
    (inducing_inj _ _ k.1))).product
      (EvenSources.decompose (A := Gpart xs .M) rfl
        (inducing_inj _ _ k.2.val) (EvenSources.goodM k.2.val)).val

def orthogonal (h : DualOrbit xs (root .D)) (k : SourceIndex .D w) :
    Refinement (modelRow h i w k) :=
  (EvenSources.decompose (A := Bpart xs .D) rfl
    (inducing_inj _ _ k.1) (EvenSources.badD k.1)).val.product
      (EvenReal.refineMatrix k.2.val.1 k.2.val.2.1.1 k.2.val.2.1.2
        k.2.val.2.2.1 k.2.val.2.2.2 (A := Gpart xs .D) rfl)

theorem size_orthogonal (h : DualOrbit xs (root .D)) (k : SourceIndex .D w) :
    (orthogonal i w h k).size =
    EvenSources.count (Bpart xs .D) (badSource .D k.1) *
      EvenReal.number k.2.val.1 k.2.val.2.1.1 k.2.val.2.1.2
        k.2.val.2.2.1 k.2.val.2.2.2 (Gpart xs .D) := by
    unfold orthogonal
    erw [Refinement.size_product,EvenReal.size_refineMatrix]
    exact congrArg (· * _) (EvenSources.decompose (A := Bpart xs .D) rfl
      (inducing_inj _ _ k.1) (EvenSources.badD k.1)).prop

theorem size_unchanged (c : Component) (S : Source) (hi : Function.Injective S.incl) :
    (Refinement.unchanged (rowOf c S hi)).size = if c.S.rank = S.rank then 1 else 0 := by
  rw [Refinement.size_unchanged,rowOf]
  split <;> rfl

theorem size_symplectic (h : DualOrbit xs (root .C)) (k : SourceIndex .C w) :
    (symplectic i w h k).size =
    EvenSources.count (Bpart xs .C) (badSource .C k.1) *
      (if (Gpart xs .C).S.rank = (datum .C k.2.val).rank then 1 else 0) := by
  unfold symplectic
  erw [Refinement.size_product,size_unchanged]
  exact congrArg (· * _) (EvenSources.decompose (A := Bpart xs .C) rfl
    (inducing_inj _ _ k.1) (EvenSources.badC k.1)).prop

theorem size_metaplectic (h : DualOrbit xs (root .M)) (k : SourceIndex .M w) :
    (metaplectic i w h k).size =
    (if (Bpart xs .M).S.rank = (badSource .M k.1).rank then 1 else 0) *
      EvenSources.count (Gpart xs .M) (datum .M k.2.val) := by
  unfold metaplectic
  erw [Refinement.size_product,size_unchanged]
  exact congrArg (_ * ·) (EvenSources.decompose (A := Gpart xs .M) rfl
    (inducing_inj _ _ k.2.val) (EvenSources.goodM k.2.val)).prop

end IntegralTerms

end BMSZ.Counting.Cartans
