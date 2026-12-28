import CombUnipotent.Theory.GoodIntegralOscillatorLower
import CombUnipotent.Theory.GoodIntegralOscillatorBoundary
import CombUnipotent.Theory.SiegelResidualRallis

/-! # The full lower row of Lemma 7.9(d) for a specified Siegel problem -/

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
include hc

abbrev Z (hc : Q.s = .Cstar) : Q.family.Residue (Lower Q.xs) :=
  residue Q.family Q.factors.k hc Q.setup.size

theorem matched : SiegelResidual.SignsMatch (Z Q hc) :=
  match_signs Q.family Q.factors.k hc _

theorem rigid (r : Lower Q.xs) :
    ((Z Q hc).d r).space = (Q.family.d Q.factors.k).space ∧
    ((Z Q hc).d r).j = Q.family.j ∧ ((Z Q hc).d r).ι = Q.family.ι :=
  ⟨same_space Q.family Q.factors.k hc _ r,(Z Q hc).left r,(Z Q hc).right r⟩

theorem character (r : Lower Q.xs) (a : Q.R.native.K) :
    SiegelResidual.lower (Z Q hc) r a =
      SiegelRankOne.det Q.R a ^ (-(((r.val.1 : ℤ) - r.val.2)/2)) :=
  SiegelResidual.lower_sign _ _ (matched Q hc)
    (SiegelRankOne.large hc Q.factors.k Q.family) a

theorem opposite (r : Lower Q.xs) (a : Q.R.native.K) :
    SiegelResidual.lower (Z Q hc) (SiegelResidual.reverse r) a =
      (SiegelResidual.lower (Z Q hc) r a)⁻¹ :=
  SiegelResidual.opposite_sign _ _ (matched Q hc)
    (SiegelRankOne.large hc Q.factors.k Q.family) a

theorem endpoint (hk : Q.xs.sum = 2) : SiegelResidual.Simple (Z Q hc) :=
  fun r ↦ SiegelCharacter.lower_irr _ hk r

theorem simple_of_rows (h : 2 < Q.xs.sum → ∀ r, Conclusion ((Z Q hc).d r).ambient) :
    SiegelResidual.Simple (Z Q hc) := by
  rcases Q.setup.size.eq_or_lt with hk|hk
  · exact endpoint Q hc hk.symm
  exact fun r ↦ (h hk r).simple

variable (h : ClassicalInput)
include h

theorem result (r : Lower Q.xs) : Conclusion ((Z Q hc).d r).ambient :=
  Average.lower_result (Z Q hc) Q.setup Q.factors.k hc r h

theorem simple : SiegelResidual.Simple (Z Q hc) := fun r ↦ (result Q hc h r).simple

theorem metric (r : Lower Q.xs) :
    UnitaryForm (fun g ↦ SiegelResidual.row (Z Q hc) r g)
      (Average.haar ((Z Q hc).d r) (SiegelVacuum.lower _ Q.setup Q.factors.k hc r)) :=
  Average.lower (Z Q hc) Q.setup Q.factors.k hc r h

theorem kernel (r : Lower Q.xs) :
    (SiegelVacuum.average ((Z Q hc).d r)
      (SiegelVacuum.lower (Z Q hc) Q.setup Q.factors.k hc r)).ker =
        relations (Symplectic.source ((Z Q hc).d r).ambient) :=
  SiegelVacuum.lower_kernel _ Q.setup Q.factors.k hc r (simple Q hc h r)

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
