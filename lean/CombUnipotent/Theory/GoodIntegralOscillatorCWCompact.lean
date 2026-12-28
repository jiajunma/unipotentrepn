import CombUnipotent.Theory.GoodIntegralOscillatorCWExact

/-! # Strong compact continuity throughout the generated family -/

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

variable {R : ClassicalGroup} {X : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  {π : R.G →* (X →L[ℂ] X)}

namespace ModuleOf

theorem compact (h : ModuleOf R π) (x : X) :
    Continuous fun k ↦ π (R.native.K.subtype k) x := by
  induction h with
  | lift d p =>
    exact (trivial_strong d.ambient x).comp continuous_subtypeVal
  | scalar b n c =>
    rcases c with rfl|rfl
    · exact Relation.principal b n.continuous x
    exact Relation.principal b (n.continuous.comp continuous_inv) x
  | twist χ _ ih =>
    exact (χ.cont.comp continuous_subtypeVal).smul (ih x)
  | indexed _ ih =>
    exact continuous_pi fun i ↦ ih i (x i)
  | pair _ _ ih jh =>
    exact (ih x.1).prodMk (jh x.2)
  | sub _ _ _ _ ih =>
    exact (ih x.val).subtype_mk _

theorem inverse (h : ModuleOf R π) (x : X) :
    Continuous fun k ↦ π (R.native.K.subtype k)⁻¹ x := by
  simpa only [Function.comp_def,map_inv] using (h.compact x).comp continuous_inv

end ModuleOf
end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
