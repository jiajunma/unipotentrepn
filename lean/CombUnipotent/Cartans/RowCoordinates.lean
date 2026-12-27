import CombUnipotent.Cartans.DoubleEntry

/-! # Which restricted Cartan rows already use the integral group as their ambient group -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace Refinement

variable {G H : Type} [Group G] [Group H] {R : Option (Row G)} {S : Option (Row H)}

def InCoordinates (D : Refinement R) := ∀ z, Function.Bijective (D.row z).incl

theorem inCoordinates_empty : (empty (G := G)).InCoordinates :=
  fun z ↦ Empty.elim z

theorem inCoordinates_single (r : Row G) (h : Function.Bijective r.incl) :
    (single r).InCoordinates := fun _ ↦ h

theorem InCoordinates.product {D : Refinement R} {E : Refinement S}
    (hD : D.InCoordinates) (hE : E.InCoordinates) : (D.product E).InCoordinates :=
  fun z ↦ (hD z.1).prodMap (hE z.2)

theorem full_source {c : Component} (hc : c.b.full = true)
    (S : Source) (hi : Function.Injective S.incl) :
    (unchanged (rowOf c S hi)).InCoordinates := by
  unfold rowOf
  by_cases h : c.S.rank = S.rank
  · rw [dite_eq_left h]
    exact inCoordinates_single _ (fullEquiv (S := S) hc (Fintype.equivOfCardEq h)).bijective
  · rw [dite_eq_right h]
    exact inCoordinates_empty

end Refinement

namespace Extension

variable {G H A : Type} [Group G] [Group H] [Group A] [Finite A]
  (L : Line H) (φ : H →* A) (hi : Function.Injective φ) (e : G ≃* H)

theorem split_coordinates {χ : A →* ℂ} {a : A} (h : Double φ χ a) :
    (split L φ hi e h).val.InCoordinates := by
  have hφ : Function.Injective φ.rangeRestrict := fun _ _ hh ↦ hi (congrArg Subtype.val hh)
  exact fun _ ↦ (show Function.Bijective φ.rangeRestrict from
    ⟨hφ,φ.rangeRestrict_surjective⟩).comp e.bijective

theorem one_coordinates (h : Function.Surjective φ) :
    (one L φ hi e h).val.InCoordinates :=
  fun _ ↦ (show Function.Bijective φ from ⟨hi,h⟩).comp e.bijective

end Extension

end BMSZ.Counting.Cartans
