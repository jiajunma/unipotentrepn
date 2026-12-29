import CombUnipotent.Howe.ProjectionLower

/-!
# From real velocities to the complex skew matrices

Embed each real velocity by reversing the matrix chart. The resulting
map goes from the scalar extension of the real enveloping algebra to
the enveloping algebra of the complex matrices.
-/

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

open Orbit.MYD _root_.ACResult FamilyBounds Orbit.Levi
open BMSZ.AC Counting.Continuation BMSZ.Theory.Annihilator Theory.GoodOscillator
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {S : ClassicalGroup} (d : S.CoverData)

def unchart (Y : realLie d) : matrixLie S.space :=
  ⟨(matrices S.space).symm Y.val,by
    obtain ⟨X,hX,h⟩ := Y.prop
    change matrices S.space X = _ at h
    rw [← h,AlgEquiv.symm_apply_apply]
    exact hX.1⟩

theorem unchart_tangent (Y : real S.space) :
    unchart d (tangentMatrix d Y) = ⟨Y.val,Y.prop.1⟩ :=
  Subtype.ext ((matrices S.space).symm_apply_apply Y.val)

abbrev complexUEA (S : ClassicalGroup) := UniversalEnvelopingAlgebra ℂ (matrixLie S.space)

def matrixGenerator : realLie d →ₗ⁅ℝ⁆ complexUEA S where
  toFun Y := UniversalEnvelopingAlgebra.ι ℂ (unchart d Y)
  map_add' Y Z := by
    rw [← map_add]
    exact congrArg _ (Subtype.ext (map_add (matrices S.space).symm Y.val Z.val))
  map_smul' a Y := by
    simp only [RingHom.id_apply]
    have he : unchart d (a • Y) = a • unchart d Y :=
      Subtype.ext (map_smul (matrices S.space).symm a Y.val)
    rw [he]
    exact (UniversalEnvelopingAlgebra.ι ℂ).toLinearMap.map_smul_of_tower a (unchart d Y)
  map_lie' {Y Z} := by
    rw [← LieHom.map_lie]
    apply congrArg
    apply Subtype.ext
    change (matrices S.space).symm (Y.val * Z.val - Z.val * Y.val) = _
    rw [map_sub,map_mul,map_mul]
    rfl

def toMatrix : algebraAt d →ₐ[ℂ] complexUEA S := extend (matrixGenerator d)

theorem toMatrix_axis (Y : real S.space) :
    toMatrix d ((generators d).i Y) =
      UniversalEnvelopingAlgebra.ι ℂ (⟨Y.val,Y.prop.1⟩ : matrixLie S.space) := by
  change extend (matrixGenerator d) (inclusion (realLie d) (tangentMatrix d Y)) = _
  rw [extend_inclusion]
  exact congrArg (UniversalEnvelopingAlgebra.ι ℂ) (unchart_tangent d Y)

end BMSZ.Theory.Paper.Howe
