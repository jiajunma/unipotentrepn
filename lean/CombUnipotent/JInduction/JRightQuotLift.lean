import CombUnipotent.JInduction.Passage
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.RepresentationTheory.Intertwining

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G X Y Z : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

/-- Surjective intertwiners of a finite group have equivariant lifts. -/
theorem cell_quotient_lift [Finite G] (A : Representation ℂ G X) (B : Representation ℂ G Y) (C : Representation ℂ G Z) (f : A.IntertwiningMap B) (hf : Function.Surjective f) (i : C.IntertwiningMap B) : ∃ j : C.IntertwiningMap A, ∀ z, f (j z) = i z := by
  letI := Fintype.ofFinite G
  have hcard : Nat.card G ≠ 0 := (Nat.card_pos (α := G)).ne'
  haveI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr hcard⟩
  let F := IntertwiningMap.equivLinearMapAsModule A B f
  let I := IntertwiningMap.equivLinearMapAsModule C B i
  have hF : Function.Surjective F := hf
  obtain ⟨L, hL⟩ := IsSemisimpleModule.lifting_property F hF I
  refine ⟨(IntertwiningMap.equivLinearMapAsModule C A).symm L, ?_⟩
  intro z
  exact LinearMap.congr_fun hL z

end BMSZ.Counting.JInduction
