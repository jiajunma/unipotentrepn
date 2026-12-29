import CombUnipotent.Analysis.ThetaCompactAction

/-! # A locally finite vector generates a finite orbit span
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Analysis.SectionTen.HarishChandra
open scoped Classical

theorem orbit_finite {G X : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    (r : G →* Module.End ℂ X) (x : X)
    (h : ∃ U : Submodule ℂ X, FiniteDimensional ℂ U ∧ ∀ g, r g x ∈ U) :
  FiniteDimensional ℂ (orbit r x) := by
  obtain ⟨U, hU, hx⟩ := h
  letI := hU
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  rw [orbit, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  exact hx g

end BMSZ.AC.Rees
