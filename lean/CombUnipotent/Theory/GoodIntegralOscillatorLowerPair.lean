import CombUnipotent.Theory.GoodIntegralOscillatorPartner
import CombUnipotent.Theory.GoodIntegralOscillatorRegular

/-! # The Haar-normalized bilinear pairing of opposite lower full lifts -/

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

theorem partner :
    ∃ E : (Z Q hc).space r ≃L⋆[ℂ] (Z Q hc).space (reverse r),
      E (SiegelResidual.gamma (Z Q hc) r) =
        SiegelResidual.gamma (Z Q hc) (reverse r) ∧
        ∀ g x, E (SiegelResidual.row (Z Q hc) r g x) =
          SiegelResidual.row (Z Q hc) (reverse r) g (E x) :=
  Opposite.partner (Z Q hc) (reverse r) (matched Q hc)
    (SiegelRankOne.large hc Q.factors.k Q.family)

def conjugacy := (partner Q hc r).choose

theorem vacuum_eq :
    conjugacy Q hc r (SiegelResidual.gamma (Z Q hc) r) =
        SiegelResidual.gamma (Z Q hc) (reverse r) :=
  (partner Q hc r).choose_spec.1

abbrev action := residual ((Z Q hc).d r).ambient

theorem equivariant (g x) :
    conjugacy Q hc r (action Q hc r g x) =
      action Q hc (reverse r) g (conjugacy Q hc r x) :=
  (partner Q hc r).choose_spec.2 g x

abbrev hermitian :=
  Average.haar ((Z Q hc).d r) (SiegelVacuum.lower (Z Q hc) Q.setup Q.factors.k hc r)

def bilinear : Pairing ((Z Q hc).space (reverse r)) ((Z Q hc).space r) :=
  (Pair.form (conjugacy Q hc r) (hermitian Q hc (reverse r))).flip

theorem pairing_formula (x y) :
    bilinear Q hc r x y = hermitian Q hc (reverse r) (conjugacy Q hc r y) x := rfl

theorem value :
    ∃ a : ℝ, 0 < a ∧
      bilinear Q hc r (SiegelResidual.gamma (Z Q hc) (reverse r))
        (SiegelResidual.gamma (Z Q hc) r) = a := by
  rw [pairing_formula,vacuum_eq]
  exact Average.ground_positive _ _ ((Z Q hc).phase (reverse r))

theorem paired (h : Tests Q hc) :
    Paired (SiegelResidual.row (Z Q hc) (reverse r)) (SiegelResidual.row (Z Q hc) r)
      (bilinear Q hc r) :=
  Pair.flipped (a := action Q hc r) (b := action Q hc (reverse r))
    (conjugacy Q hc r) (metric_of_tests Q hc h (reverse r)) (equivariant Q hc r)

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
