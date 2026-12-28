import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalMotion

/-! # Absolute convergence before exchanging Schrödinger and source coordinates -/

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


namespace Orbital
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
variable {S A U R : ClassicalGroup} {l m n : ℕ} {d : ClassicalGroup.Diagram S A U R l m n}
  {D : Frame R.space} {k : K n} {r κ : ℕ}
  (a : Aligned D d.D₀.howe d.D₀.basis k)
  (h : Appears S.sig A.sig U.sig r κ) (ph : d.Phases)

theorem coefficient (v : Model n) (g : S.G) :
    (∫ x, values d k v g x * conj (values d k v 1 x)) =
    d.ambient.coeff (1,g) ((turnModel k).op.symm v) (bar ((turnModel k).op.symm v)) := by
  simp only [values,rotated_one,Oscillator.coeff,Implementer.coeff_apply,bar_bar]
  rw [← (turnModel k).iso,ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem measurable_norm {G X : Type} [Group G] [MeasurableSpace G] [MeasurableSpace X]
    {dx : Measure X} {f : G → X → ℂ} (M : Motion dx f) :
    Measurable fun z : G × X ↦ ‖f z.1 z.2‖ * ‖f 1 z.2‖ :=
  M.jointly.norm.mul (M.one.comp measurable_snd).norm

include a h ph

theorem absolute_positive (v : Model n) (hv : ∀ x, v x = (‖v x‖ : ℂ)) :
    absolute S.dg volume (values d k v) := by
  have hv' (g : S.G) (x : Analysis.Coord n) :
      values d k v g x = (‖values d k v g x‖ : ℂ) := by
    rw [values,pullback a h ph g]
    exact hv _
  have he (g : S.G) : d.ambient.coeff (1,g) ((turnModel k).op.symm v)
      (bar ((turnModel k).op.symm v)) =
        ((∫ x, ‖values d k v g x‖ * ‖values d k v 1 x‖ : ℝ) : ℂ) := by
    rw [← coefficient,← integral_complex_ofReal]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x ↦ ?_
    exact (congrArg₂ (· * ·) (hv' g x)
      ((congrArg conj (hv' 1 x)).trans (Complex.conj_ofReal _))).trans
        (Complex.ofReal_mul _ _).symm
  have hi : Integrable (fun g : S.G ↦
      ∫ x, ‖values d k v g x‖ * ‖values d k v 1 x‖) S.dg := by
    have hi := (SiegelVacuum.absolute d h ((turnModel k).op.symm v)
      (bar ((turnModel k).op.symm v))).re
    exact hi.congr (Filter.Eventually.of_forall fun g ↦ congrArg Complex.re (he g))
  refine (integrable_prod_iff (measurable_norm (motion a h ph v)).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · refine Filter.Eventually.of_forall fun g ↦ ?_
    exact ((rotated d k v g).memLp 2 (by norm_num) volume).norm.integrable_mul
      ((rotated d k v 1).memLp 2 (by norm_num) volume).norm
  simpa only [norm_mul,Real.norm_eq_abs,abs_norm] using hi

theorem absolute_dominated (u : Model n) (hu : u ∈ dominated n) :
    absolute S.dg volume (values d k u) := by
  obtain ⟨w,v,hv⟩ := hu
  have hn (x) : 0 ≤ w x := (norm_nonneg _).trans (hv x).2
  have hb := absolute_positive a h ph v fun x ↦ by
    rw [(hv x).1,Complex.norm_of_nonneg (hn x)]
  have le (g : S.G) (x : Analysis.Coord n) : ‖values d k u g x‖ ≤ ‖values d k v g x‖ := by
    simp only [values,pullback a h ph g,(hv _).1,Complex.norm_of_nonneg (hn _)]
    exact (hv _).2
  refine Integrable.mono' hb (measurable_norm (motion a h ph u)).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [norm_mul,Real.norm_eq_abs,abs_norm]
  exact mul_le_mul (le _ _) (le _ _) (norm_nonneg _) (norm_nonneg _)

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
