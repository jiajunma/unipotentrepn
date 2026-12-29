import CombUnipotent.Howe.WeylRealLines
import CombUnipotent.Howe.VacuumContraction
import CombUnipotent.Classical.Weights

/-!
# The vacuum weights of the two quadratic actions

Contract the polarized trace in the Schwartz model itself. The two
opposite differences of signatures record precomposition by an
inverse on the domain and postcomposition on the codomain.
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
variable (P : SchrödingerPair S A)

theorem schrodinger_vacuum (T : Module.End ℂ (S.V →ₗ[ℂ] A.V))
    (D : Module.End ℂ (S.space.polarization A.space))
    (he : ∀ x : S.space.polarization A.space, T x = (D x).val) :
    quad P.model.basis T (Analysis.Vacuum.vector P.dim) =
      -(LinearMap.trace ℂ _ D / 2) • Analysis.Vacuum.vector P.dim := by
  have hs : ∀ x ∈ S.space.polarization A.space, T x ∈ S.space.polarization A.space := by
    intro x hx
    rw [show T x = _ from he ⟨x,hx⟩]
    exact (D ⟨x,hx⟩).prop
  have hD : T.restrict hs = D := LinearMap.ext fun x ↦ Subtype.ext (he x)
  have h := (BMSZ.Howe.schrodingerCCR P).vacuum rfl
    (S.space.isCompl_polarization_creation A.space P.model.howe)
    (fun f hf g hg ↦ (S.space.orthogonal_polarization A.space P.model.howe _).mpr hg _ hf)
    (fun f hf g hg ↦ (S.space.orthogonal_creation A.space P.model.howe _).mpr hg _ hf) (S := T) hs
    (fun _ hx ↦ Schrodinger.kills P.model.basis
      ((S.space.mem_polarization_iff_eigen A.space _).mp hx))
  rw [hD] at h
  exact h

theorem compact_target_scalar (Y : S.space.k) :
    quad P.model.basis (pushTarget A.V Y.val) (Analysis.Vacuum.vector P.dim) =
      ((((A.space.gradingSignature.2 : ℂ) - A.space.gradingSignature.1) *
        LinearMap.trace ℂ _ (S.space.positiveAction Y)) / 2) • Analysis.Vacuum.vector P.dim := by
  erw [schrodinger_vacuum P _ (S.space.targetAction A.space P.model.howe Y) (fun _ ↦ rfl),
    S.space.trace_targetAction]
  congr 1
  ring

theorem compact_source_scalar (Y : A.space.k) :
    quad P.model.basis (pushSource S.V Y.val) (Analysis.Vacuum.vector P.dim) =
      ((((S.space.gradingSignature.1 : ℂ) - S.space.gradingSignature.2) *
        LinearMap.trace ℂ _ (A.space.positiveAction Y)) / 2) • Analysis.Vacuum.vector P.dim := by
  erw [schrodinger_vacuum P _ (S.space.sourceAction A.space P.model.howe Y) (fun _ ↦ rfl),
    S.space.trace_sourceAction]
  congr 1
  ring

end BMSZ.Theory.Paper.Howe
