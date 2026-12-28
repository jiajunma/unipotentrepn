import CombUnipotent.Theory.GoodIntegralOscillatorFiniteLower

/-! # The residual sequence via closed images, without smooth factorization -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

variable {S R : ClassicalGroup} {n : ℕ} {Ω : Oscillator (R.G × S.G) n}
open RootDensity ActualMargins
open Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open ClassicalGroup.Family

namespace LowerFamily

open ClassicalGroup.Family.SiegelFactors

variable (Q : SiegelProblem) (hc : Q.s = .Cstar)
open SiegelResidual (reverse)
open Rallis.Opposite
open SiegelResidual SiegelFrobenius

theorem by_closed (h : Tests Q hc)
    (evals : Evaluations Q.factors (Z Q hc)) (boundary : Boundary Q.factors)
    (hu : Separate Q.factors) (hl : OppositeTypes Q.factors (Z Q hc))
    (length : AtMost (SiegelResidual.factor Q.factors).τ (Q.xs.sum + 1))
    (hup : ClosedSum Q.factors) (hlo : ∀ L, Nonempty (Dual Q.factors L) → ClosedLower (Z Q hc) L)
    (hr : Relation.ClosedProjections (SiegelResidual.factor Q.factors).τ (Z Q hc).action) :
    Q.Rallis := by
  obtain ⟨L,⟨B⟩⟩ := Directional.reciprocal_exists (chart Q.factors)
    (Q.factors.natural _).continuous
  let u := fun i ↦ Classical.choice (copy Q.factors i boundary)
  let e := fun j ↦ Classical.choice (SiegelResidual.image Q.factors (Z Q hc) B j evals)
  let p := fun j ↦ Classical.choice (finite_projection Q hc j h hr B (e (reverse j)))
  exact SiegelResidual.sequence Q.factors (Z Q hc) B (fun j ↦ finite_dual Q hc j h)
    e p hc Q.setup u hup hu (matched Q hc) (simple_of_tests Q hc h)
    (hlo L ⟨B⟩) (hl L ⟨B⟩) (Relation.images hr) length

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
