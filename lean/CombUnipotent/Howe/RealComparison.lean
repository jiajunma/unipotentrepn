import CombUnipotent.Howe.ProjectedCycles

/-!
# The full comparison on the given pair without a polynomial input

Choose a single model for the oscillator, including the two vacuum
characters, before the orbit, the source, the measure and the integral.
-/

noncomputable section
namespace BMSZ.AC.Bundles
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.QuotientDual
open Analysis MeasureTheory BMSZ.Howe.SmoothTower
open Theory Theory.GoodTower Theory.InducedUnitary
open Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.RootDensity Fock
open scoped Classical Fibres TensorProduct
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable {S A : ClassicalGroup}

theorem real_comparison (P : SchrödingerPair S A) :
    ∃ (d : ℕ) (α : (Fin d → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V))
      (β : (Fin d → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)),
    letI := (pullback α β).toAlgebra
    letI := (pullback β α).toAlgebra
    ∃ (a : ClassicalLift.Points A → Pol (Fin d) → Pol (Fin d))
      (b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a)
      (Z : AC.Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b)
      (hs : ClassicalCover (ClassicalLift.source S A))
      (ht : ClassicalCover (ClassicalLift.target S A)),
    letI := moment_tower (of_pullback α β Z.src)
    letI := moment_tower (of_pullback β α Z.tgt)
    letI := moment_comm (V := A.V) (W := S.V) (ι := Fin d)
    letI := moment_scalar (V := A.V) (ι := Fin d)
    VacuumComparison P Z ∧ ∀ xs : DualPart, DualPart.RegularDescent xs (finrank ℂ A.V) →
      (shape S.space xs).Nonempty →
    let ys := DualPart.momentDescent xs (finrank ℂ A.V)
    ∃ L : GroupOf (ClassicalLift.source S A) ys →ₗ[ℂ]
          GroupOf (dualCover (ClassicalLift.target S A)) xs,
      Geometric (ClassicalLift.source S A) (ClassicalLift.target S A) ys xs L hs ht ∧
      GivenMeasurements P Z hs ht xs L ∧
      ∀ (B : Action A.G) (dg : Measure A.G) [dg.IsHaarMeasure] (D : IntegralModel P B dg),
        ∃ M : HC (ClassicalLift.source S A) (FinitePart A (operators B)),
          RealizesFinite P.source (operators B) M (FinitePart A (operators B)).subtype ∧
          M.FiniteLength ∧ (M.bounded ys →
            Projected P Z hs ht xs L D M (FinitePart A (operators B)).subtype) := by
  obtain ⟨d,α,β,a,b,Z,_,hz⟩ := vacuum_model P
  letI := (pullback α β).toAlgebra
  letI := (pullback β α).toAlgebra
  letI := moment_tower (of_pullback α β Z.src)
  letI := moment_tower (of_pullback β α Z.tgt)
  letI := moment_comm (V := A.V) (W := S.V) (ι := Fin d)
  letI := moment_scalar (V := A.V) (ι := Fin d)
  obtain ⟨hs,ht⟩ := actual_sheets P.dual Z.chart.dual
  exact ⟨d,α,β,a,b,Z,hs,ht,hz,fun _ h hx ↦ analytic_measurements P Z hs ht h hx⟩

end BMSZ.AC.Bundles
