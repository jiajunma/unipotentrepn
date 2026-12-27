import CombUnipotent.Unitary.GradedGenerating

/-! # Realize every signed diagram and remove the last restriction on compact incidence -/

noncomputable section

namespace BMSZ.TypeA.Induction.Graded
open BMSZ.Orbit BMSZ.Orbit.SYD Module LinearMap

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Module.End ℂ V} {N : Module.End ℂ W} {F E : SYD} {xs : DualPart}

theorem realize (F : SYD) :
    ∃ C : Sides (String.space (String.blocks F)), Label C (String.X (String.blocks F)) F := by
  let M := String.blocks F
  have hd (i : Fin F.length) : finrank ℂ (M i).V = (F.get i).1 + (F.get i).2 := by
    rw [← (M i).space.gradingSignature_sum]
    change (String.basic (F.get i)).space.gradingSignature.1 +
      (String.basic (F.get i)).space.gradingSignature.2 = _
    rw [String.basic_signature]
  choose C hc using fun i ↦ exists_sides (hd i)
  obtain ⟨E,⟨he,h⟩,_⟩ := read (grading_odd M C) (String.columns F)
  have hl : E.length = F.length := by rw [← len_cols,he,len_cols]
  have he' : E = F := by
    apply List.ext_getElem hl
    intro i hi hj
    have hv := (read_slot M C h ⟨i,hj⟩).trans (hc _)
    rw [value,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] at hv
    exact hv
  exact ⟨_,he' ▸ h⟩

theorem incidence_iff : Incidence F E ↔ E = oppose F.tail := by
  obtain ⟨C,h⟩ := realize F
  exact incidence_of_label h

theorem corrected_iff : Incidence F (oppose E) ↔ E = F.tail := by
  rw [incidence_iff]
  exact ⟨fun h ↦ by simpa using congrArg oppose h,fun h ↦ congrArg oppose h⟩

end BMSZ.TypeA.Induction.Graded
