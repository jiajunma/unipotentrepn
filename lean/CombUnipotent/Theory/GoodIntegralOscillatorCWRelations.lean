import CombUnipotent.Theory.GoodIntegralOscillatorByClosed
import CombUnipotent.Analysis.IntegralCycleFamilyGlobalizationFrechet
import CombUnipotent.Theory.GoodIntegralOscillatorCW

/-! # Closed coordinate projections from closed images in the common category -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms

namespace CW

variable {R : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : R.G →* (X →L[ℂ] X)} {σ : R.G →* (Y →L[ℂ] Y)}

theorem ClosedAt.relations (h : ClosedAt R) (hp : ModuleOf R π) (hs : ModuleOf R σ) :
    Relation.ClosedProjections π σ := by
  intro N hc hi
  have hn := ModuleOf.sub (.pair hp hs) N hc (fun g z hz ↦ hi g _ _ hz)
  let a := (ContinuousLinearMap.fst ℂ X Y).comp N.subtypeL
  let b := (ContinuousLinearMap.snd ℂ X Y).comp N.subtypeL
  have ea : Prod.fst '' (N : Set (X × Y)) = Set.range a := by
    ext x
    exact ⟨fun ⟨z,hz,e⟩ ↦ ⟨⟨z,hz⟩,e⟩,fun ⟨z,e⟩ ↦ ⟨z.val,z.prop,e⟩⟩
  have eb : Prod.snd '' (N : Set (X × Y)) = Set.range b := by
    ext y
    exact ⟨fun ⟨z,hz,e⟩ ↦ ⟨⟨z,hz⟩,e⟩,fun ⟨z,e⟩ ↦ ⟨z.val,z.prop,e⟩⟩
  rw [ea,eb]
  exact ⟨h hn hp a (fun _ _ ↦ rfl),h hn hs b (fun _ _ ↦ rfl)⟩

theorem ClosedRange.relations (h : ClosedRange) (hp : ModuleOf R π) (hs : ModuleOf R σ) :
    Relation.ClosedProjections π σ :=
  ClosedAt.relations (R := R) h hp hs

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
