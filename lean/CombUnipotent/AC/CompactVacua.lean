import CombUnipotent.AC.AppliedModel
import CombUnipotent.AC.ClassicalVacuum
import CombUnipotent.Analysis.IntegralCycleReflectionModel
import CombUnipotent.Homogeneous.PaintSpace

/-! # The two prescribed covers in the algebraic comparison -/

noncomputable section
namespace BMSZ.AC
open Module Orbit ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Cycle Cycle.Stabilizer Cycle.Stabilizer.SquareRoot
open OrbitFibre OrbitFibre.Polarized Graded
open scoped Classical


open InductionStep Symplectic PolynomialImage

namespace CompactVacuum

variable {S A : Stage} (hd : A.sig.kind = S.sig.kind.dual)

include hd

theorem source : ClassicalCover (sourceCover S A) :=
  classical_cover A.space A.sig.kind _ (signed_source hd)

theorem target : ClassicalCover (targetCover S A) :=
  classical_cover S.space S.sig.kind _ (signed_target hd)

theorem squares :
    VacuumSquares (sourceCover S A) (targetCover S A)
      A.space.gradingSignature S.space.gradingSignature := by
  have ha := stage_valid A
  rw [hd] at ha
  rcases kinds S.sig.kind with ⟨γ,hγ⟩|hq
  · apply ordinary_squares (ordinary_law hd hγ)
    · rwa [← hγ]
    rw [← hγ]
    exact stage_valid S
  apply star_squares (star_law hd hq) _ hq ha (stage_valid S)
  rw [← hd]
  exact stage_kind A

theorem dual : S.space.IsHoweDual A.space := by
  apply Homogeneous.dual_spaces (stage_kind S)
  rw [← hd]
  exact stage_kind A

end CompactVacuum

/-- All ordered stage pairs. The target vacuum uses the negative exponent.
Both restriction equations hold for any choices of the indicated lines. -/
def CompactVacua (S A : Stage) : Prop :=
  A.sig.kind = S.sig.kind.dual →
  ClassicalCover (sourceCover S A) ∧ ClassicalCover (targetCover S A) ∧
  VacuumSquares (sourceCover S A) (targetCover S A)
    A.space.gradingSignature S.space.gradingSignature ∧
  (∀ (a : Two.CompactLine S.native.defining) (d : Two.CompactLine A.native.defining),
    (∀ y : A.native.K, Two.zeta a d 1 y = (sourceCover S A).vacuum (lift d y)) ∧
    (∀ z : S.native.K, Two.zeta a d z 1 = (targetCover S A).vacuum (lift a z))) ∧
  AppliedModel (sourceCover S A) (targetCover S A)

theorem compact_vacua (S A : Stage) : CompactVacua S A := by
  intro hd
  have hs := CompactVacuum.source hd
  have ht := CompactVacuum.target hd
  have hv := CompactVacuum.squares hd
  exact ⟨hs,ht,hv,fun a d ↦ ⟨zeta_source a d,zeta_target a d⟩,
    applied_model (CompactVacuum.dual hd) hs ht hv⟩

open Fock

/-- Lemma 8.3 on the given stages in every full chart. Both algebra
structures are the moment pullbacks and the action on polynomials uses
the actual source character. No algebraic oscillator is assumed. -/
theorem lemma_8_3_stages {S A : Stage} (hd : A.sig.kind = S.sig.kind.dual)
    {ι : Type} [Fintype ι] {α : (ι → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V)}
    {β : (ι → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)}
    (C : Chart S.space A.space α β) (ho : LinearMap.range β = S.space.polarization A.space)
    {N : Type} [AddCommGroup N] [Module (Poly A.V) N] [Module ℂ N]
    [IsScalarTower ℂ (Poly A.V) N] [Module.Finite (Poly A.V) N]
    (u : group A.space A.sig.kind → N →+ N) (d : Compatible (sourceCover S A) u)
    (hr : Mixed.LocallyAlgebraic (sourceCover S A) (compactOp d)) :
    letI := (pullback α β).toAlgebra
    letI := (pullback β α).toAlgebra
    letI := moment_comm (V := A.V) (W := S.V) (ι := ι)
    Module.Finite (Poly S.V)
      (Moment.Theta (Poly A.V) (Poly S.V) (FullChart.source C ho (sourceCover S A)) u) := by
  let := (pullback α β).toAlgebra
  let := (pullback β α).toAlgebra
  let := moment_comm (V := A.V) (W := S.V) (ι := ι)
  let Z := FullChart.model C ho rfl rfl (sourceCover S A) (targetCover S A)
  have h := Z.apply_results (CompactVacuum.source hd) (CompactVacuum.target hd)
    (CompactVacuum.squares hd) Z.polynomial_results
  exact h.1 N u d hr

end BMSZ.AC
