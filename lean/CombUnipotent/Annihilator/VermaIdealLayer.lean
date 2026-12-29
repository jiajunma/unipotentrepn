import CombUnipotent.Annihilator.IdealImageStable
import CombUnipotent.Annihilator.DufloCriterion

/-! # Primitive annihilators detected on quotients of Verma modules
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Standards
open Module Wall BMSZ.Theory.Annihilator
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I} (Z : Standards R Y)

open Composition

theorem ideal_of_verma_quotient (c : Central R) {ν η : B.Weight} {J : TwoSidedIdeal D.U}
    (h : PrimitiveAt (c.χ ν) J)
    (ha : ∀ a, (∀ x, (Z.obj η).d a x ∈ idealImage (Z.obj η) J) → a ∈ J) :
    ∃ w : R.weyl, (Y.obj (Z.label (w.val ν))).ann = J := by
  obtain ⟨ho, N, hn, rfl⟩ := h
  obtain ⟨i, _, hi⟩ := primitive_layer (Z.series η) Y.simple hn
    (Composition.ideal_stable (Z.obj η) N.ann) (Composition.ideal_apply (Z.obj η) N.ann)
    (fun a h' ↦ ha a (fun x ↦ h' x Submodule.mem_top))
  obtain ⟨μ, rfl⟩ := Z.label_surjective i
  rw [← hi] at ho
  obtain ⟨w, hw⟩ := Z.orbit_of_head c R.centre_orbits ho
  exact ⟨w, by rw [hw, hi]⟩

end BMSZ.Counting.Continuation.AV.Standards
