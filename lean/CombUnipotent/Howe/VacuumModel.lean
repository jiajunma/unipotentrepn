import CombUnipotent.Howe.VacuumComparison
import CombUnipotent.AC.PolynomialModel

/-!
# The algebraic part of a fixed real oscillator

All choices precede the selection of any source module. A single
model works for the full lift and each good image filtration.
-/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot
open scoped TensorProduct

theorem vacuum_model {S A : ClassicalGroup} (P : ClassicalGroup.SchrödingerPair S A) :
    ∃ (d : ℕ) (α : (Fin d → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V))
      (β : (Fin d → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)),
      letI := (pullback α β).toAlgebra
      letI := (pullback β α).toAlgebra
      ∃ (a : ClassicalLift.Points A → Pol (Fin d) → Pol (Fin d))
        (b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a)
        (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b),
        Z.PolynomialResults ∧ VacuumComparison P Z := by
  obtain ⟨d,α,β,a,b,Z,hZ⟩ := polynomial_model (ClassicalLift.source S A)
    (ClassicalLift.target S A) P.model.howe
  letI := (pullback α β).toAlgebra
  letI := (pullback β α).toAlgebra
  exact ⟨d,α,β,a,b,Z,hZ,vacuum_comparison P Z⟩

theorem stage_vacuum_model {S A : Stage}
    (P : ClassicalGroup.SchrödingerPair S.toClassicalGroup A.toClassicalGroup) :
    ∃ (d : ℕ) (α : (Fin d → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V))
      (β : (Fin d → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)),
      letI := (pullback α β).toAlgebra
      letI := (pullback β α).toAlgebra
      ∃ (a : G A → Pol (Fin d) → Pol (Fin d))
        (b : TargetMove (Poly A.V) (Poly S.V) (G S) a)
        (Z : Model (sourceCover S A) (targetCover S A) α β b),
        Z.PolynomialResults ∧ VacuumComparison P Z :=
  vacuum_model P

end BMSZ.AC
