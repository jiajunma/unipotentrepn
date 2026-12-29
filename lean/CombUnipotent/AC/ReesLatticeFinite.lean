import CombUnipotent.AC.ReesLatticePart

/-! # Finite generation descends to the restricted Lie operators
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open scoped Classical

variable {Y L : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [IsScalarTower ℂ Plane Y] [AddCommGroup L] [Module ℂ L]
    (D : L →ₗ[ℂ] End Plane Y) {P : Submodule Plane Y} (hd : Preserves D P)

theorem lattice_finite (hf : Module.Finite (part D) (overPart D hd)) :
    Module.Finite (part (latticeLie D hd)) P := by
  let e : overPart D hd → P := fun y ↦ ⟨y.val,y.prop⟩
  obtain ⟨T,hT⟩ := hf.fg_top
  constructor
  refine ⟨T.image e,top_unique ?_⟩
  intro x _
  let y : overPart D hd := ⟨x.val,x.prop⟩
  have hy : y ∈ Submodule.span (part D) (↑T : Set (overPart D hd)) := by
    rw [hT]; trivial
  change e y ∈ Submodule.span (part (latticeLie D hd)) (↑(T.image e) : Set P)
  clear_value y
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span (Finset.mem_image_of_mem e hz)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul a z _ ih =>
    obtain ⟨b,hb⟩ := lattice_part D hd a.prop
    have he : e (a • z) = b • e z := Subtype.ext (hb (e z)).symm
    rw [he]
    exact Submodule.smul_mem _ _ ih

end BMSZ.AC.Rees
