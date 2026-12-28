import CombUnipotent.Theory.GoodDoubleMomentNative

/-! # Exponential rectangular truncation on both quotient realizations -/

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
    (h : Two.Margins S.sig A.sig U.sig μ)

include h

theorem rectangular (w : Window S.sig A.sig U.sig μ θ φ) (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) :
    ∃ W : Weighted (S.dg.prod A.dg) (exponent S A θ φ) Z.Ω.integrand,
      ∀ x y R T,
      ‖Z.Ω.form x y - ∫ z in box S A R T, Z.Ω.integrand z x y ∂S.dg.prod A.dg‖ ≤
        Real.exp (-min (S.sig.kind.alpha * θ * R) (S.sig.kind.alpha * φ * T)) *
          (W.estimate.c * W.estimate.p x * W.estimate.q y) := by
  obtain ⟨W⟩ := (native Z h w).joint
  exact ⟨W,fun x y R T ↦ cutoff W (continuous_exponent _ _ _ _).measurable x y
    (Z.Ω.absolute x y) (measurable_box _ _ _ _) (outside hθ hφ)⟩

theorem quotient [PolynormableSpace ℂ E] [FirstCountableTopology E]
    (w : Window S.sig A.sig U.sig μ θ φ) (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) :
    ∃ W : Weighted (S.dg.prod A.dg) (exponent S A θ φ) Z.Ω.integrand,
      ∀ x y R T,
      let u := ∫ z in box S A R T, Z.Ω.integrand z x y ∂S.dg.prod A.dg
      let bound := Real.exp (-min (S.sig.kind.alpha * θ * R) (S.sig.kind.alpha * φ * T)) *
        (W.estimate.c * W.estimate.p x * W.estimate.q y)
      ‖Z.I.left.form (Z.I.fromLeft x) (Z.I.fromLeftDual y) - u‖ ≤ bound ∧
      ‖Z.I.right.form (Z.I.fromRight x) (Z.I.fromRightDual y) - u‖ ≤ bound := by
  have := S.σfinite
  have := A.σfinite
  obtain ⟨W,hw⟩ := rectangular Z h w hθ hφ
  obtain ⟨e₁,e₂,_⟩ := Z.agreement
  refine ⟨W,fun x y R T ↦ ?_⟩
  rw [← e₁,← e₂]
  exact ⟨hw x y R T,hw x y R T⟩

end BMSZ.Theory.GoodDoubleMoment
