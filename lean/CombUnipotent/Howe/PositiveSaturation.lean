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

/-- A vector is contained in a finite space preserved by every compact endomorphism. -/
theorem saturation (hf : FiniteTypes M.K) (x : X) : ∃ R : Submodule ℂ X, FiniteDimensional ℂ R ∧ x ∈ R ∧ ∀ T : Module.End ℂ X, (∀ g, Commute T (M.K g)) → ∀ z ∈ R, T z ∈ R := by
  obtain ⟨S, hS, hfin, hx⟩ := M.orbit x
  letI : FiniteDimensional ℂ S := hfin
  obtain ⟨R, hRfin, hSR, hR⟩ := hf.saturate S hS
  exact ⟨R, hRfin, hSR hx, hR⟩

end BMSZ.AC.PositiveQuotient
