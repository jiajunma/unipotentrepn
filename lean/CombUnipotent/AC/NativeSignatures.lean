import CombUnipotent.AC.NativeLift
import CombUnipotent.Analysis.NativeOscillator

/-! # Lemma 8.4 on every dual admissible signature -/

noncomputable section
namespace BMSZ.AC
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Fock OrbitFibre.Polarized
open Analysis.Symplectic Analysis.Heisenberg Fock.Schrodinger
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer Cycle.Stabilizer.SquareRoot
open scoped TensorProduct

variable {S A : ClassicalGroup}

/-- JAMS Lemma 8.4. One chart and vacuum isomorphism for the given
Schrödinger pair work for all finite length sources. -/
def Native.Lemma84 (P : ClassicalGroup.SchrödingerPair S A) : Prop :=
  ∃ (d : ℕ) (α : (Fin d → ℂ) →ₗ[ℂ] (A.V →ₗ[ℂ] S.V))
    (β : (Fin d → ℂ) →ₗ[ℂ] (S.V →ₗ[ℂ] A.V)),
    letI := (pullback α β).toAlgebra
    letI := (pullback β α).toAlgebra
    ∃ (a : ClassicalLift.Points A → Pol (Fin d) → Pol (Fin d))
      (b : TargetMove (Poly A.V) (Poly S.V) (ClassicalLift.Points S) a)
      (Z : Model (ClassicalLift.source S A) (ClassicalLift.target S A) α β b),
      let := moment_tower (of_pullback α β Z.src)
      let := moment_tower (of_pullback β α Z.tgt)
      let := moment_comm (V := A.V) (W := S.V) (ι := Fin d)
      let := moment_scalar (V := A.V) (ι := Fin d)
      Z.PolynomialResults ∧ VacuumComparison P Z ∧
      ∃ e : Pol (Fin d) ≃ₗ[ℂ] vacuumPart P,
        Z.VacuumMap (Fock.Schrodinger.op P.model.basis) (Analysis.Vacuum.vector P.dim) e ∧
        ∀ (X : Type) [AddCommGroup X] [Module ℂ X] (M : HC (ClassicalLift.source S A) X),
          M.FiniteLength → Native.Result P Z e M (nativeRelations P Z M)

theorem lemma_8_4_native (P : ClassicalGroup.SchrödingerPair S A) : Native.Lemma84 P := by
  obtain ⟨d,α,β,a,b,Z,hZ,hv⟩ := vacuum_model P
  letI := (pullback α β).toAlgebra
  letI := (pullback β α).toAlgebra
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := A.V) (W := S.V) (ι := Fin d)
  let := moment_scalar (V := A.V) (ι := Fin d)
  obtain ⟨e,h,_⟩ := Z.vacuum_coordinates P.model.basis
  exact ⟨d,α,β,a,b,Z,hZ,hv,e,h,fun _ _ _ M hm ↦ Native.lifted M h hm⟩

/-- Both signs, all six kinds and every valid signature, including the
allowed zero dimensions. No chart or oscillator is supplied as an input. -/
theorem lemma_8_4_signatures (s a : Analysis.RootDensity.Signature) (hd : a.kind = s.kind.dual) :
    Native.Lemma84 (ClassicalGroup.standardPair s a hd) :=
  lemma_8_4_native _

end BMSZ.AC
