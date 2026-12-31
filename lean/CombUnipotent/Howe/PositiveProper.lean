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

/-- Surjectivity detects proper subspaces by inverse image. -/
theorem proper_comap (hp : Function.Surjective p) {A : Submodule ℂ Y} (ha : A ≠ ⊤) : A.comap p ≠ ⊤ := by
  intro h
  apply ha
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨x, hx⟩ := hp y
  have hx' : x ∈ A.comap p := by
    rw [h]
    exact Submodule.mem_top
  have hx'' : p x ∈ A := hx'
  rwa [hx] at hx''

end BMSZ.AC.PositiveQuotient
