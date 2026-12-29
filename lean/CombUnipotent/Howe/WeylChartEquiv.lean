import CombUnipotent.Howe.WeylInverse

/-!
# The chart isomorphism on both enveloping algebras

Check both compositions on their respective generators. Surjectivity
is used for the full invariant preimages and for the intersection of
the unrestricted differentiated images.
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

theorem from_to_matrix (u : algebraAt d) : fromMatrix d (toMatrix d u) = u := by
  have h : u ∈ Algebra.adjoin ℂ (Set.range (inclusion (realLie d))) := by
    rw [generators_span]
    trivial
  induction h using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨X,rfl⟩ := hu
    rw [toMatrix_incl,fromMatrix_axis]
  | algebraMap c => rw [AlgHom.commutes,AlgHom.commutes]
  | add u v _ _ h k => rw [map_add,map_add,h,k]
  | mul u v _ _ h k => rw [map_mul,map_mul,h,k]

theorem to_from_matrix : (toMatrix d).comp (fromMatrix d) = AlgHom.id ℂ (complexUEA S) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change toMatrix d (fromMatrix d (UniversalEnvelopingAlgebra.ι ℂ X)) =
    UniversalEnvelopingAlgebra.ι ℂ X
  obtain ⟨x,y,rfl⟩ := skew_decomposition d X
  rw [map_add,map_smul,map_add,map_smul,fromMatrix_axis,fromMatrix_axis,
    map_add,map_smul,toMatrix_incl,toMatrix_incl]

def matrixEquiv : algebraAt d ≃ₐ[ℂ] complexUEA S :=
  AlgEquiv.ofAlgHom (toMatrix d) (fromMatrix d) (to_from_matrix d)
    (AlgHom.ext (from_to_matrix d))

theorem matrix_onto : Function.Surjective (toMatrix d) := (matrixEquiv d).surjective

theorem matrix_injective : Function.Injective (toMatrix d) := (matrixEquiv d).injective

end BMSZ.Theory.Paper.Howe
