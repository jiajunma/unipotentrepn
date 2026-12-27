import CombUnipotent.Cartans.MatrixLines

/-! # Signed decompositions into the actual matrix orbits in all ranks -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct
open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
open Paired Diagonal
open Continuation

namespace EvenReal

open Wreath.TypeD Wreath.TypeD.Lines
attribute [local instance] even_normal

variable (t s r c d : ℕ)

theorem nonempty (hn : 0 < 2*t + s + r + c + d) :
    Nonempty (TypeD.Coordinates t s r c d) := by
  rw [← Fintype.card_pos_iff]
  simp only [TypeD.Coordinates,Doubled,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  omega

def unpaired (hn : 0 < s + r + c + d) :
    DoubleCosets id (fun _ : Unit ↦ real t s r c d 1) (full t s r c d) := by
  have := nonempty t s r c d (by omega)
  exact (source t s r c d).oneStabilizer (colourQuotient t s r c d) (signed_cut _)
    (unpaired_odd t s r c d hn)

def pairedOnly (a : SignedPerm (TypeD.Coordinates t 0 0 0 0)) (ha : parity a = -1) :
    DoubleCosets id (fun z : Bool ↦ real t 0 0 0 0 (Line.axis a z)) (full t 0 0 0 0) := by
  have : 0 < t := by
    by_contra! hh
    have ht : t = 0 := by omega
    subst t
    have h0 : IsEmpty (TypeD.Coordinates 0 0 0 0 0) := by
      simp [TypeD.Coordinates,Doubled]
    norm_num [parity_apply] at ha
  have := nonempty t 0 0 0 0 (by omega)
  exact (source t 0 0 0 0).twoStabilizers (colourQuotient t 0 0 0 0) (signed_cut _)
    (paired_even t 0 false (.inl rfl)) a ha

def empty :
    DoubleCosets id (fun _ : Unit ↦ real 0 0 0 0 0 1) (full 0 0 0 0 0) where
  chart _ := (source 0 0 0 0 0).orientation (even _) (colourQuotient 0 0 0 0 0) 1
  square _ _ := rfl
  apart _ _ _ _ _ _ := Subsingleton.elim _ _
  cover w := by
    change SignedPerm (TypeD.Coordinates 0 0 0 0 0) at w
    have h0 : IsEmpty (TypeD.Coordinates 0 0 0 0 0) := by
      simp [TypeD.Coordinates,Doubled]
    have hw : w ∈ even _ := mem_even.mpr (by simp [parity_apply])
    refine ⟨(),⟨w,hw⟩,1,?_⟩
    change w * 1 * (source 0 0 0 0 0).incl 1 = w
    simp

theorem ordinary_trace (hn : 0 < s + r + c + d) (g : even (TypeD.Coordinates t s r c d)) :
    (full t s r c d).trace g = (real t s r c d 1).trace g := by
  simpa using ((unpaired t s r c d hn).character g).symm

theorem paired_trace (a : SignedPerm (TypeD.Coordinates t 0 0 0 0)) (ha : parity a = -1)
    (g : even (TypeD.Coordinates t 0 0 0 0)) :
    (full t 0 0 0 0).trace g = (real t 0 0 0 0 1).trace g +
      (real t 0 0 0 0 a).trace g := by
  simpa [Fintype.sum_bool,Line.axis,add_comm] using ((pairedOnly t a ha).character g).symm

theorem empty_trace (g : even (TypeD.Coordinates 0 0 0 0 0)) :
    (full 0 0 0 0 0).trace g = (real 0 0 0 0 0 1).trace g := by
  simpa using (empty.character g).symm

end EvenReal

end BMSZ.Counting.Cartans
