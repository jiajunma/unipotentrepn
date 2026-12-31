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

/-- Two proper invariant submodules cannot span a module with a largest proper submodule. -/
theorem proper_sum (L : M.Parts) (hL : L.val ≠ ⊤)
    (hm : ∀ P : M.Parts, P.val ≠ ⊤ → P ≤ L)
    (hU : M.Invariant U) (hS : M.Invariant S)
    (hu : U ≠ ⊤) (hs : S ≠ ⊤) : U ⊔ S ≠ ⊤ := by
  intro h
  have hU' := hm (⟨U, hU⟩ : M.Parts) hu
  have hS' := hm (⟨S, hS⟩ : M.Parts) hs
  change U ≤ L.val at hU'
  change S ≤ L.val at hS'
  apply hL
  apply top_unique
  rw [← h]
  exact sup_le hU' hS'

end BMSZ.AC.PositiveQuotient
