import CombUnipotent.Theory.GoodDoubleMomentFamily

/-! # A common quantitative error at the two quotient spaces -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

open Symplectic.Two

variable {S A U : ClassicalGroup} {l m : ℕ} {B : Oscillator (S.G × A.G) l}
    {C : Oscillator (U.G × S.G) m} {μ θ φ : ℝ}
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
    (Z : Two.Averages S.dg A.dg π J B C S.sig A.sig U.sig S.native.coord
      A.native.coord μ A.native.profile)

private theorem rate (s : Kind) {T : ℝ} (h : 0 ≤ T) :
    T / 4 ≤ s.alpha * (1 / 2) * T := by
  cases s <;> norm_num [Kind.alpha,Kind.mult] <;> linarith


/-- At the uniform half-unit choice every real form admits the same
decay rate in a square cut-off. The gauges are local to the given
coefficient spaces. -/
theorem square [PolynormableSpace ℂ E] [FirstCountableTopology E]
    (h : All S.dg A.dg (exponent S A (1/2) (1/2)) Z.Ω.integrand) :
    ∃ W : Weighted (S.dg.prod A.dg) (exponent S A (1/2) (1/2)) Z.Ω.integrand,
      ∀ x y T, 0 ≤ T →
      let u := ∫ z in box S A T T, Z.Ω.integrand z x y ∂S.dg.prod A.dg
      let bound := Real.exp (-T / 4) * (W.estimate.c * W.estimate.p x * W.estimate.q y)
      ‖Z.I.left.form (Z.I.fromLeft x) (Z.I.fromLeftDual y) - u‖ ≤ bound ∧
      ‖Z.I.right.form (Z.I.fromRight x) (Z.I.fromRightDual y) - u‖ ≤ bound := by
  have := S.σfinite
  have := A.σfinite
  obtain ⟨W⟩ := h.joint
  obtain ⟨hl,hr,_⟩ := Z.agreement
  refine ⟨W,fun x y T ht ↦ ?_⟩
  have he (z) (hz : z ∉ box S A T T) : T / 4 ≤ exponent S A (1/2) (1/2) z := by
    have ho := outside (θ := 1/2) (φ := 1/2) (by norm_num) (by norm_num) z hz
    rw [min_self] at ho
    exact (rate _ ht).trans ho
  have hw := cutoff W (continuous_exponent _ _ _ _).measurable x y
    (Z.Ω.absolute x y) (measurable_box _ _ _ _) he
  rw [← hl x y,← hr x y,neg_div]
  exact ⟨hw,hw⟩

end BMSZ.Theory.GoodDoubleMoment
