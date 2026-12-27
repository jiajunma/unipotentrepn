import CombUnipotent.Cartans.ProductMatch
import CombUnipotent.Cartans.EvenSources

/-! # Cartan rows in the integral subgroup before testing a simple character -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

variable {G H : Type} [Group G] [Group H]

/-- A disjoint list of signed parameter spaces over a single inducing term. -/
structure Refinement (R : Option (Row G)) where
  Index : Type
  [finite : Fintype Index]
  row : Index → Row G
  comparison : Matched id row R

attribute [instance] Refinement.finite

namespace Refinement
variable {R : Option (Row G)} {S : Option (Row H)}

def empty : Refinement (none : Option (Row G)) :=
  ⟨Empty,Empty.elim,inferInstanceAs (IsEmpty Empty)⟩

def single (R : Row G) : Refinement (some R) where
  Index := Unit
  row _ := R
  comparison := by
    refine ⟨⟨⟨fun x ↦ x.2,fun y ↦ ⟨(),y⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩,fun _ _ _ ↦ rfl,?_⟩⟩
    intro z x g a b ha hb
    exact R.line.sign_independent rfl ha hb

def unchanged : (R : Option (Row G)) → Refinement R
  | none => empty
  | some r => single r

def product (D : Refinement R) (E : Refinement S) : Refinement (pairRows R S) where
  Index := D.Index × E.Index
  row := paired D.row E.row
  comparison := D.comparison.product E.comparison

def size (D : Refinement R) := Fintype.card D.Index

theorem size_product (D : Refinement R) (E : Refinement S) :
    (D.product E).size = D.size * E.size :=
  Fintype.card_prod _ _

theorem size_unchanged (R : Option (Row G)) :
    (unchanged R).size = if R.isSome then 1 else 0 := by
  cases R
  · exact Fintype.card_eq_zero (α := Empty)
  · exact Fintype.card_unit

theorem character (D : Refinement R) (g : G) :
    (∑ z, (D.row z).trace g) = rowTrace R g :=
  D.comparison.trace g

end Refinement

end BMSZ.Counting.Cartans
