import CombUnipotent.Howe.HarishNative
import CombUnipotent.Theory.JAMSNativeDerivedLaws

/-! # The differential used for the tower is the full-path differential of the paper -/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open GoodOscillator BMSZ.Howe.CenterTransfer BMSZ.Howe.JointTest

open JAMS JAMS.Family UniversalEnvelopingAlgebra
open scoped Matrix.Norms.Operator

variable {s : Signature} {b : BasisAt s} (hb : Adapted b)
  {X : Action (standardGroup s).G} (h : CasselmanWallach (standardGroup_cover s) (operators X))

def columnBasis (hb : Adapted b) : Adaptation (standardGroup s).space s.dim (family s.kind) :=
  ⟨b,hb⟩

def paperChange (hb : Adapted b) :
    algebraAt (standardGroup_cover s) ≃ₐ[ℂ] (family s.kind).U s.dim :=
  matrixComparison (nativeModel (standardGroup_cover s)) (columnBasis hb)

theorem paperChange_gen (x : realLie (standardGroup_cover s)) :
    paperChange hb (inclusion _ x) = ι ℂ (nativeColumn hb x) := by
  let v := nativeModel (standardGroup_cover s)
  have e := matrixComparison_axis v (columnBasis hb) (skewChart v.cover x)
  rw [skewElement_real] at e
  exact e

theorem paper_differentiates :
    Differentiates (classicalMatrix b) X
      ((actionDiff _ h).comp (paperChange hb).symm.toAlgHom) := by
  have : PolynormableSpace ℂ X.V := h.poly
  have : SeparatingDual ℂ X.V := Moment.separating
  intro c hc
  obtain ⟨x,hx⟩ := native_velocity_exists (s := s) hc
  refine ⟨nativeColumn hb x,?_,?_⟩
  · rw [native_coordinates_velocity]
    exact matrix_entries_velocity (standardGroup s).native.represent
      (nativeCoordinates b) (native_coordinates_group b) hx
  intro u L
  change HasDerivAt _ (L (actionDiff _ h ((paperChange hb).symm (ι ℂ (nativeColumn hb x))) u)) 0
  rw [← paperChange_gen,AlgEquiv.symm_apply_apply]
  exact WeakAction.generator_test (standardGroup_cover s) h.toSmoothModerate.weakAction x u L hc hx

theorem paper_derived :
    (actionDiff _ h).comp (paperChange hb).symm.toAlgHom =
      classicalDerived hb (X := X) h.toSmoothModerate :=
  classical_derived_unique hb h.toSmoothModerate (paper_differentiates hb h)

end BMSZ.Theory.Paper.Howe
