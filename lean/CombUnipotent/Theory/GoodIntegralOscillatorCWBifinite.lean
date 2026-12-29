import CombUnipotent.Theory.GoodIntegralOscillatorCWFiniteTest
import CombUnipotent.Theory.WavefrontColumnProfiles

/-! # All compact bifinite tests belong to the common test space -/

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
open InducedUnitary (operators)

namespace CW.Images
attribute [local instance] dk_inv
variable {R : ClassicalGroup}
open WavefrontRow.Incidence.Germs (action)
open Moment
variable {A B : Theory.Action R.G}
open WavefrontRow.Incidence.Germs.Column
variable {φ ψ : R.G → ℂ}

theorem bifinite_mem (m : LiftMultiplicity R) (hφ : φ ∈ testFunctions R.G)
    (hf : Bifinite R.native.K φ) : φ ∈ tests R := by
  apply left_mem m hφ
  obtain ⟨S,hS,_,h⟩ := hf.1
  let T : Module.Dual ℂ S →ₗ[ℂ] (R.G → ℂ) :=
    ⟨⟨fun L g ↦ L ⟨_,h g⟩,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  apply Submodule.finiteDimensional_of_le (S₂ := T.range)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  exact ⟨(LinearMap.proj k).comp S.subtype,rfl⟩

end CW.Images
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
