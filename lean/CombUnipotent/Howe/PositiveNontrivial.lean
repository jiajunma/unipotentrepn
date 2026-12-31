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
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  {N : HC s Y} {p : X →ₗ[ℂ] Y}

/-- A surjection to a nonzero space rules out the zero source. -/
theorem source_nontrivial [Nontrivial Y] (hp : Function.Surjective p) : ¬ Subsingleton X := by
  intro h
  haveI : Subsingleton X := h
  obtain ⟨y₁, y₂, hy⟩ := exists_pair_ne Y
  obtain ⟨x₁, hx₁⟩ := hp y₁
  obtain ⟨x₂, hx₂⟩ := hp y₂
  apply hy
  calc
    y₁ = p x₁ := hx₁.symm
    _ = p x₂ := congrArg p (Subsingleton.elim x₁ x₂)
    _ = y₂ := hx₂

end BMSZ.AC.PositiveQuotient
