import CombUnipotent.JInduction.JPowerModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Module BMSZ.Counting.Continuation.AV
open scoped Classical TensorProduct

variable {G H E U Z X : Type} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup X] [Module ℂ X]

/-- The image of the subtype inputs is the full list of pure powers. -/
theorem homogeneous_input_range (d : ℕ) (E : Type) [AddCommGroup E] [Module ℂ E] : (Powers.space (E := E) ⊤ d).subtype '' (Set.range (homogeneousInput d (E := E))) = (fun ν : Module.Dual ℂ E => (⇑ν : E → ℂ)^d) '' ((⊤ : Submodule ℂ (Module.Dual ℂ E)) : Set (Module.Dual ℂ E)) := by
  ext x
  constructor
  · rintro ⟨y, ⟨ν, rfl⟩, rfl⟩
    exact ⟨ν, Submodule.mem_top, rfl⟩
  · rintro ⟨ν, _, rfl⟩
    exact ⟨homogeneousInput d ν, ⟨ν, rfl⟩, rfl⟩

end BMSZ.Counting.JInduction
