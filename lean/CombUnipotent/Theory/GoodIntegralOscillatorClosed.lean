import CombUnipotent.Theory.GoodIntegralOscillatorCompactPair

/-! # Closed projection of the integral relation for the reciprocal scalar series -/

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
variable (r : Lower Q.xs)
open Rallis.Opposite
open SiegelResidual SiegelFrobenius

variable (h : Tests Q hc)
  (hr : Relation.ClosedProjections (SiegelResidual.factor Q.factors).τ (Z Q hc).action)

include hr in
theorem closed_left :
    Relation.LeftClosed (SiegelResidual.factor Q.factors).τ (SiegelResidual.row (Z Q hc) r) := by
  let p : (∀ j, (Z Q hc).space j) →L[ℂ] (Z Q hc).space r := ContinuousLinearMap.proj r
  apply Relation.factor hr p
  · exact fun y ↦ ⟨Pi.single r y,Pi.single_eq_same _ _⟩
  exact fun _ _ ↦ rfl

variable {L : Sections Q.R} (B : Dual Q.factors L)
  (e : Image Q.factors (Z Q hc) B (reverse r))

include hr h in
theorem integral_map :
    ∃ p : (SiegelResidual.factor Q.factors).X →L[ℂ] (Z Q hc).space r,
      (∀ w x, bilinear Q hc r w (p x) =
        SiegelResidual.integral Q.factors (Z Q hc) B (reverse r) e w x) ∧
      ∀ g x, p ((SiegelResidual.factor Q.factors).τ g x) =
        SiegelResidual.row (Z Q hc) r g (p x) := by
  have : BaireSpace (SiegelResidual.factor Q.factors).X := frechet_baire _
  have ht := Relation.principal (chart Q.factors) (Q.factors.natural _).continuous
  exact Relation.transpose (π := (SiegelResidual.factor Q.factors).τ)
    (paired Q hc r h) (integral_continuous _ _ _ _ e) (integral_adjoint _ _ _ _ e)
    (complete ((Z Q hc).d r).ambient) (closed_left Q hc r hr)
    (compact_smoothing Q hc r h) (accepts_compact ht) ht Q.R.native.separates

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
