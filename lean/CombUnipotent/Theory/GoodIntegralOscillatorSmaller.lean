import CombUnipotent.Theory.GoodIntegralOscillatorResidue

/-! # The exact list of lower compact tests and its empty endpoint -/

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

theorem room (hk : 2 < Q.xs.sum) (r : Lower Q.xs) :
    2 ≤ ((Z Q hc).H r).sig.dim := by
  have hs := (Z Q hc).size r
  have he := Q.setup.star_even (by rw [hc]; rfl)
  omega

def problem (hc : Q.s = .Cstar) (hk : 2 < Q.xs.sum) (r : Lower Q.xs) : Problem :=
  let z := Z Q hc
  let d := z.d r
  let a := SiegelVacuum.lower z Q.setup Q.factors.k hc r
  ⟨_,_,(z.phase r).middle,(z.phase r).large,scope d a (room Q hc hk r)⟩

theorem pair (hk : 2 < Q.xs.sum) (r : Lower Q.xs) :
    (problem Q hc hk r).S = group r ∧ (problem Q hc hk r).R = Q.R := ⟨rfl,rfl⟩

theorem on_member (hk : 2 < Q.xs.sum) (r : Lower Q.xs) (e : (problem Q hc hk r).Model) :
    Conclusion ((Z Q hc).d r).ambient :=
  of_model _ (SiegelVacuum.lower _ Q.setup Q.factors.k hc r)
    ((Z Q hc).phase r) (problem Q hc hk r).appears e

def Tests (hc : Q.s = .Cstar) :=
  ∀ (hk : 2 < Q.xs.sum) (r : Lower Q.xs), (problem Q hc hk r).Model

theorem empty (hk : Q.xs.sum = 2) : Tests Q hc := fun h ↦ (hk.not_gt h).elim

theorem simple_of_tests (h : Tests Q hc) : SiegelResidual.Simple (Z Q hc) :=
  simple_of_rows Q hc fun hk r ↦ on_member Q hc hk r (h hk r)

theorem metric_of_tests (h : Tests Q hc) (r : Lower Q.xs) :
    UnitaryForm (fun g ↦ SiegelResidual.row (Z Q hc) r g)
      (Average.haar ((Z Q hc).d r) (SiegelVacuum.lower _ Q.setup Q.factors.k hc r)) := by
  rcases Q.setup.size.eq_or_lt with hk|hk
  · exact Average.endpoint (Z Q hc) Q.setup Q.factors.k hc r hk.symm
  have hm := admissible_of_model ((Z Q hc).d r) ((Z Q hc).phase r)
    (problem Q hc hk r).appears (h hk r)
  exact Average.unitary_of_admissible _ _ ((Z Q hc).phase r)
    (on_member Q hc hk r (h hk r)) hm

theorem gamma (r : Lower Q.xs) : SiegelResidual.gamma (Z Q hc) r ≠ 0 :=
  vacuum _ (SiegelVacuum.lower _ Q.setup Q.factors.k hc r) ((Z Q hc).phase r)

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
