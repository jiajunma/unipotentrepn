import CombUnipotent.Theory.GoodDoubleMomentModel

/-! # Arbitrary rates of escape of the two cut-offs -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis
open Analysis.SectionTen.InductionStep
open Analysis.RootDensity Analysis.QuotientDual
open Analysis.Symplectic Analysis.Heisenberg
open Analysis.Positive Analysis.ActualMargins
open MeasureTheory
open scoped Classical

open Filter Topology

theorem escape {ι : Type*} {f : Filter ι} {R T : ι → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : Tendsto R f atTop) (ht : Tendsto T f atTop)
    (C : ℝ) : Tendsto (fun i ↦ Real.exp (-min (a * R i) (b * T i)) * C) f (𝓝 0) := by
  have hm : Tendsto (fun i ↦ min (a * R i) (b * T i)) f atTop := by
    refine tendsto_atTop.mpr fun r ↦ ?_
    filter_upwards [tendsto_atTop.mp (hr.const_mul_atTop ha) r,
      tendsto_atTop.mp (ht.const_mul_atTop hb) r] with i h₁ h₂
    exact le_min h₁ h₂
  simpa only [Function.comp_def,zero_mul] using
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hm)).mul_const C

open Symplectic.Two

variable {S A U : ClassicalGroup} {l m : ℕ} {B : Oscillator (S.G × A.G) l}
    {C : Oscillator (U.G × S.G) m} {μ θ φ : ℝ}
    {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
    (Z : Two.Averages S.dg A.dg π J B C S.sig A.sig U.sig S.native.coord
      A.native.coord μ A.native.profile)
    (h : Two.Margins S.sig A.sig U.sig μ)

include h in
theorem exhaust (w : Window S.sig A.sig U.sig μ θ φ) (hθ : 0 < θ) (hφ : 0 < φ)
    {ι : Type*} {f : Filter ι} {R T : ι → ℝ} (hr : Tendsto R f atTop) (ht : Tendsto T f atTop)
    (x y) :
    Tendsto (fun i ↦ ∫ z in box S A (R i) (T i), Z.Ω.integrand z x y ∂S.dg.prod A.dg)
      f (𝓝 (Z.Ω.form x y)) := by
  obtain ⟨W,hw⟩ := rectangular Z h w hθ.le hφ.le
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (escape (mul_pos S.sig.kind.alpha_pos hθ) (mul_pos S.sig.kind.alpha_pos hφ) hr ht
        (W.estimate.c * W.estimate.p x * W.estimate.q y)) (fun _ ↦ norm_nonneg _) ?_)
  exact fun i ↦ (norm_sub_rev _ _).trans_le (hw x y (R i) (T i))

end BMSZ.Theory.GoodDoubleMoment
