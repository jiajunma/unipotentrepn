import CombUnipotent.Howe.PositiveSlice
import CombUnipotent.Howe.SheetSubspaces
import CombUnipotent.AC.HCIrreducible

noncomputable section
namespace BMSZ.AC.PositiveQuotient

open Module
open scoped ComplexConjugate
variable {X : Type} [AddCommGroup X] [Module ℂ X]
  {B : Analysis.Positive.Form X} {U S R : Submodule ℂ X}
open ClassicalSpace ClassicalSpace.PolarOrbit Analysis.SectionTen.HarishChandra
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {M : HC s X}

/-- Inside an invariant subspace every vector lies in a finite compact submodule. -/
theorem finite_inside (hU : M.Stable U) {x : X} (hx : x ∈ U) :
    ∃ S : Submodule ℂ X, M.Stable S ∧ FiniteDimensional ℂ S ∧ S ≤ U ∧ x ∈ S := by
  obtain ⟨W, hW, hWfin, hxW⟩ := M.orbit x
  letI : FiniteDimensional ℂ W := hWfin
  refine ⟨W ⊓ U, ?_, ?_, inf_le_right, ⟨hxW, hx⟩⟩
  · intro g y hy
    exact ⟨hW g y hy.1, hU g y hy.2⟩
  · exact Submodule.finiteDimensional_of_le (S₂ := W)
      (show W ⊓ U ≤ W from inf_le_left)

end BMSZ.AC.PositiveQuotient
