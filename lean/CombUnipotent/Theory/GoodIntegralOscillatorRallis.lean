import CombUnipotent.Analysis.IntegralFockBlockDiagram
import CombUnipotent.Analysis.SymplecticRallisCompact
import CombUnipotent.Analysis.IntegralTenIrreducible
import CombUnipotent.Analysis.IntegralTenPrincipal
import CombUnipotent.Analysis.PositivePeterNative

/-! # The actual residual action on the upper Rallis quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis (Kind Model)
open Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.Heisenberg
open Module

namespace OscillatorChoice

open Analysis.StarExact Analysis.QuotientDual Analysis.Symplectic.Two
open Analysis.SectionTen.Moment
open MeasureTheory
attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_finite
  ClassicalGroup.dk_open

namespace Rallis

variable {R S : ClassicalGroup} {n : ℕ} (Ω : Oscillator (R.G × S.G) n)

abbrev Space := StarExact.Full (Symplectic.source Ω)

def residual : R.G →* (Space Ω →L[ℂ] Space Ω) where
  toFun := trivialAction Ω
  map_one' := ContinuousLinearMap.ext fun x ↦ by
    obtain ⟨z,rfl⟩ := (relations (Symplectic.source Ω)).mkQ_surjective x
    exact congrArg (relations (Symplectic.source Ω)).mkQ (Ω.one z)
  map_mul' g h := ContinuousLinearMap.ext fun x ↦ by
    obtain ⟨z,rfl⟩ := (relations (Symplectic.source Ω)).mkQ_surjective x
    have e := Ω.mul (g,1) (h,1) z
    rw [Prod.mk_mul_mk,one_mul] at e
    exact congrArg (relations (Symplectic.source Ω)).mkQ e

theorem inverse_compact (x : Space Ω) :
    Continuous fun k ↦ residual Ω (R.native.K.subtype k)⁻¹ x :=
  (trivial_strong Ω x).comp continuous_subtypeVal.inv

theorem complete : @CompleteSpace (Space Ω) (IsTopologicalAddGroup.rightUniformSpace _) :=
  QuotientAddGroup.completeSpace_right (Model n) (relations (Symplectic.source Ω)).toAddSubgroup

theorem separated : T2Space (Space Ω) := full_t2 _

/-- Finite length and admissibility of the lift, and the uniqueness
of its maximal proper closed subrepresentation. -/
structure FiniteHowe : Prop where
  length : ACC (residual Ω)
  multiplicity : IrreducibleMultiplicity R.native.K.subtype (residual Ω)
  howe : Howe (residual Ω)

theorem simple (h : FiniteHowe Ω) {B : Positive.Form (Space Ω)}
    (hb : UnitaryForm (fun g ↦ residual Ω g) B) :
    Positive.Irreducible (trivialFull Ω) := by
  have := separated Ω
  have ha := InductionStep.admissible (dk := R.dk) (complete Ω) (inverse_compact Ω)
    h.multiplicity
  let : UniformSpace (Space Ω) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Space Ω) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Space Ω) := complete Ω
  have ht (x : Space Ω) : Continuous fun k ↦ residual Ω (R.native.K.subtype k) x :=
    (trivial_strong Ω x).comp continuous_subtypeVal
  exact InductionStep.irreducible hb h.length h.howe ha (accepts_compact ht)
    (inverse_compact Ω) R.native.separates

end Rallis
end OscillatorChoice

end BMSZ.Theory.GoodIntegral
