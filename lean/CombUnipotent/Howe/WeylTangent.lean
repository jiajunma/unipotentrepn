import CombUnipotent.Howe.WeylRealCenter

/-!
# The tangent space under the complex matrix chart

The matrix generators span exactly the complex tangent of the
given real presentation. All complex isometry twists preserve this
tangent, including the nonidentity component in orthogonal type.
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
open CenterTransfer
variable {B B' : Type} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
  {D : Directions S.G B} {D' : Directions A.G B'}
  (v : Realization S D) (v' : Realization A D')
open UniversalEnvelopingAlgebra

def skewElement : matrixLie S.space →ₗ[ℂ] B :=
  (complexChart v).symm.toLinearMap.comp (ι ℂ).toLinearMap

theorem chart_skew (X : matrixLie S.space) :
    complexChart v (skewElement v X) = ι ℂ X :=
  (complexChart v).apply_symm_apply _

theorem skewElement_real (X : realLie v.cover) :
    skewElement v (skewChart v.cover X) = v.element X := by
  apply (complexChart v).injective
  rw [chart_skew]
  change _ = toMatrix v.cover (v.iso (v.iso.symm _))
  rw [AlgEquiv.apply_symm_apply,toMatrix_incl]

theorem tangent_eq_range : v.tangent = LinearMap.range (skewElement v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_,skewElement_real v x⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,z,rfl⟩ := skew_decomposition v.cover y
  rw [map_add,map_smul,skewElement_real,skewElement_real]
  exact v.tangent.add_mem (Submodule.subset_span (Set.mem_range_self x))
    (v.tangent.smul_mem Complex.I (Submodule.subset_span (Set.mem_range_self z)))

def chartTwist (g : S.space.isometryGroup) : B ≃ₐ[ℂ] B :=
  ((complexChart v).trans (AC.Isometry.twist g)).trans (complexChart v).symm

theorem twist_skew (g : S.space.isometryGroup) (X : matrixLie S.space) :
    chartTwist v g (skewElement v X) = skewElement v (AC.Isometry.adjoint g X) := by
  change (complexChart v).symm (AC.Isometry.twist g (complexChart v (skewElement v X))) = _
  rw [chart_skew,AC.Isometry.twist_gen]
  rfl

theorem chartTwist_mem (g : S.space.isometryGroup) (x : B) (hx : x ∈ v.tangent) :
    chartTwist v g x ∈ v.tangent := by
  rw [tangent_eq_range] at hx ⊢
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_,(twist_skew v g y).symm⟩

end BMSZ.Theory.Paper.Howe
