import CombUnipotent.Analysis.NativeRallisDeckSpace
import CombUnipotent.Howe.SmoothSubmodule

/-! # Preservation of smooth moderate growth and finite length -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open QuotientDual StarExact StarExact.Decay
open BMSZ.Theory
open scoped Classical

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] (π : A.G →* (E →L[ℂ] E))

theorem smooth [T2Space E] (c : CasselmanWallach d π) :
    CasselmanWallach d (action d π) := by
  let X : Action A.G := {
    V := E
    act := {
      toFun := fun g ↦ (π g).toLinearMap
      map_one' := LinearMap.ext fun x ↦ by rw [map_one]; rfl
      map_mul' := fun g h ↦ LinearMap.ext fun x ↦ by rw [map_mul]; rfl }
    cont := fun g ↦ (π g).continuous }
  exact Howe.SmoothTower.smooth_sub (X := X) (d := d)
    ⟨space π,closed d π,stable d π⟩ c

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
