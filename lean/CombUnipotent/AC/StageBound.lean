import CombUnipotent.AC.QuotientBound
import CombUnipotent.AC.CompactVacua

/-! # One fixed model and all the regular quotient comparisons on a pair of stages -/

noncomputable section
namespace BMSZ.AC
open Module Orbit Orbit.Levi Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit Cycle Cayley.KS
open Homogeneous hiding Poly
open scoped Classical Fibres TensorProduct

variable {V W G H : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [Group G] [Group H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {Q : ClassicalSpace V} {s : Cover G Q} {t : Cover H P}
  {xs ys : DualPart}
open Analysis Analysis.SectionTen Graded Fock
open InductionStep Symplectic PolynomialImage
open Cycle.Stabilizer Cycle.Stabilizer.SquareRoot


namespace Bundles

/-- The model, its polynomial substitution maps and the two vacuum
characters are all chosen before the target partition. -/
def ProjectionModel (s : Cover G Q) (t : Cover H P) (hs : ClassicalCover s)
    (ht : ClassicalCover t) : Prop :=
  ∃ (d : ℕ) (α : (Fin d → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] W))
      (β : (Fin d → ℂ) →ₗ[ℂ] (W →ₗ[ℂ] V)),
    letI := (pullback α β).toAlgebra
    letI := (pullback β α).toAlgebra
    ∃ (a : G → Pol (Fin d) → Pol (Fin d))
      (b : TargetMove (Poly V) (Poly W) H a) (Z : Model s t α β b),
      letI := moment_tower (of_pullback α β Z.src)
      letI := moment_tower (of_pullback β α Z.tgt)
      letI := moment_comm (V := V) (W := W) (ι := Fin d)
      letI := moment_scalar (V := V) (ι := Fin d)
      Z.Applied ∧ ∀ xs : DualPart, DualPart.RegularDescent xs (finrank ℂ V) →
        (shape P xs).Nonempty → QuotientComparison Z hs ht xs

theorem projection_model (hs : ClassicalCover s) (ht : ClassicalCover t)
    (hv : VacuumSquares s t Q.gradingSignature P.gradingSignature) (h : AppliedModel s t) :
    ProjectionModel s t hs ht := by
  obtain ⟨d,α,β,a,b,Z,hz⟩ := h
  let := (pullback α β).toAlgebra
  let := (pullback β α).toAlgebra
  let := moment_tower (of_pullback α β Z.src)
  let := moment_tower (of_pullback β α Z.tgt)
  let := moment_comm (V := V) (W := W) (ι := Fin d)
  let := moment_scalar (V := V) (ι := Fin d)
  exact ⟨d,α,β,a,b,Z,hz,fun _ h hx ↦ quotient_comparison Z hs ht hv h hx⟩

/-- The upper comparison in (10.2) for any two quotient morphisms on the
prescribed stages. The analytic identification of the arrows is separate. -/
def StageComparison (S A : Stage) : Prop :=
  A.sig.kind = S.sig.kind.dual →
  ∃ (hs : ClassicalCover (sourceCover S A)) (ht : ClassicalCover (targetCover S A)),
    (∀ (a : Two.CompactLine S.native.defining) (d : Two.CompactLine A.native.defining),
      (∀ y : A.native.K, Two.zeta a d 1 y = (sourceCover S A).vacuum (lift d y)) ∧
      (∀ z : S.native.K, Two.zeta a d z 1 = (targetCover S A).vacuum (lift a z))) ∧
    ProjectionModel (sourceCover S A) (targetCover S A) hs ht

theorem stage_comparison (S A : Stage) : StageComparison S A := by
  intro hd
  obtain ⟨hs,ht,hv,hζ,h⟩ := compact_vacua S A hd
  exact ⟨hs,ht,hζ,projection_model hs ht hv h⟩

end Bundles

end BMSZ.AC
