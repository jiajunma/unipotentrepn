import CombUnipotent.Howe.WeylSkewLinear

/-!
# The inverse enveloping homomorphism

Real commutators are unchanged by the matrix chart. Complex
bilinearity supplies all other commutators and hence the inverse
map on the enveloping algebra.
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

open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Theory.GoodOscillator Theory.GoodIntegral.Generation FamilyBounds
open Analysis.SectionTen.Moment.Fock Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator
variable {S A : ClassicalGroup}
open Orbit.MYD _root_.ACResult Orbit.Levi
open Counting.Continuation BMSZ.Theory.Annihilator
open BMSZ.Howe BMSZ.Howe.CenterImage
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance] GoodOscillator.separates
open Complex (I)
variable (d : S.CoverData)

def skewLieExtension {B : Type} [Ring B] [Algebra ℂ B] [Algebra ℝ B] [IsScalarTower ℝ ℂ B]
    (g : realLie d →ₗ⁅ℝ⁆ B) : matrixLie S.space →ₗ⁅ℂ⁆ B where
  toLinearMap := complexLinear d g.toLinearMap
  map_lie' {X Y} := by
    let f := complexLinear d g.toLinearMap
    have he (x : realLie d) : f (skewChart d x) = g x :=
      complexLinear_real d _ x
    have hm (x y : realLie d) : f ⁅skewChart d x,skewChart d y⁆ =
        ⁅f (skewChart d x),f (skewChart d y)⁆ := by
      rw [← skewChart_lie,he,he,he,LieHom.map_lie]
    change f ⁅X,Y⁆ = ⁅f X,f Y⁆
    obtain ⟨a,b,rfl⟩ := skew_decomposition d X
    obtain ⟨c,e,rfl⟩ := skew_decomposition d Y
    simp only [add_lie,lie_add,smul_lie,lie_smul,map_smul,map_add,hm]

def unskew : matrixLie S.space →ₗ⁅ℂ⁆ algebraAt d :=
  skewLieExtension d (inclusion (realLie d))

theorem unskew_axis (X : realLie d) :
    unskew d (skewChart d X) = inclusion (realLie d) X :=
  complexLinear_real d (inclusion (realLie d)).toLinearMap X

def fromMatrix : complexUEA S →ₐ[ℂ] algebraAt d :=
  UniversalEnvelopingAlgebra.lift ℂ (unskew d)

theorem fromMatrix_axis (X : realLie d) :
    fromMatrix d (UniversalEnvelopingAlgebra.ι ℂ (skewChart d X)) =
      inclusion (realLie d) X := by
  rw [fromMatrix,UniversalEnvelopingAlgebra.lift_ι_apply,unskew_axis]

theorem toMatrix_incl (X : realLie d) :
    toMatrix d (inclusion (realLie d) X) = UniversalEnvelopingAlgebra.ι ℂ (skewChart d X) :=
  extend_inclusion (matrixGenerator d) X

end BMSZ.Theory.Paper.Howe
