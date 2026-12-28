import CombUnipotent.Theory.GoodIntegralOscillatorTubeMoments

/-! # Detecting a value on a compact fibre by vanishing moments -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis MeasureTheory Module Topology Filter
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Tube
namespace FiniteFunction

variable {K : Type} [TopologicalSpace K] [CompactSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] (A : Subalgebra ℂ (K → ℂ))

variable [μ.IsOpenPosMeasure]

theorem real_zero (g : C(K,ℂ)) (hg : g ∈ nullspace μ A)
    (hn : ∀ x, 0 ≤ (g x).re) (x : K) : (g x).re = 0 := by
  have h := (mem_nullspace ..).mp hg 1 A.one_mem
  have he : (∫ y, g y ∂μ) = 0 := by simpa only [one_apply,one_mul] using h
  have hi : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : (∫ y, (g y).re ∂μ) = 0 := by
    change (∫ y, RCLike.re (g y) ∂μ) = 0
    rw [integral_re hi,he,map_zero]
  have ht := (integral_eq_zero_iff_of_nonneg (show 0 ≤ fun y ↦ (g y).re from hn) hi.re).mp hr
  exact congrFun (Measure.eq_of_ae_eq ht g.continuous.re continuous_const) x

omit [MeasurableSpace K] [OpensMeasurableSpace K] in
theorem peak (z f : C(K,ℂ)) (hf : ∀ y, z y = 0 → 0 < (f y).re) :
    ∃ g : C(Set.range z,ℂ), (∀ y, 0 ≤ (g (image z y) * f y).re) ∧
      ∀ y, z y = 0 → 0 < (g (image z y) * f y).re := by
  let N := {y | (f y).re ≤ 0}
  have hN : IsClosed (z '' N) := z.continuous.isClosedMap N
    (isClosed_le f.continuous.re continuous_const)
  have h₀ : (0:ℂ) ∈ (z '' N)ᶜ := fun ⟨y,hy,he⟩ ↦ (hf y he).not_ge hy
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (hN.isOpen_compl.mem_nhds h₀)
  let g : C(Set.range z,ℂ) :=
    ⟨fun x ↦ (max (δ - ‖x.val‖) 0 : ℝ),
      Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_subtypeVal.norm).max continuous_const)⟩
  have he (y) : (g (image z y) * f y).re = max (δ - ‖z y‖) 0 * (f y).re := by
    change ((max (δ - ‖z y‖) 0 : ℝ) * f y).re = _
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  refine ⟨g,fun y ↦ ?_,fun y hy ↦ ?_⟩
  · rw [he]
    by_cases hm : ‖z y‖ < δ
    · have ht : 0 < (f y).re := by
        by_contra! hy
        apply h (show z y ∈ Metric.ball 0 δ by simpa [Metric.mem_ball] using hm)
        exact ⟨y,hy,rfl⟩
      exact mul_nonneg (le_max_right _ _) ht.le
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hm)),zero_mul]
  rw [he,hy,norm_zero,sub_zero,max_eq_left hδ.le]
  exact mul_pos hδ (hf y hy)

theorem at_fibre (z f : C(K,ℂ)) (hz : ⇑z ∈ A) (hs : (fun x ↦ conj (z x)) ∈ A)
    (hf : f ∈ nullspace μ A) (x : K) (hx : z x = 0) (h : ∀ y, z y = 0 → f y = f x) :
    f x = 0 := by
  by_contra hn
  let w := conj (f x) • f
  have hw (y) (hy : z y = 0) : 0 < (w y).re := by
    change 0 < (conj (f x) * f y).re
    rw [h y hy,mul_comm,Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hn
  obtain ⟨g,hg,hg'⟩ := peak z w hw
  have ht := continuous_mul μ A z hz hs g w ((nullspace μ A).smul_mem _ hf)
  exact (hg' x hx).ne' (real_zero μ A _ ht hg x)

end FiniteFunction
end OscillatorChoice.Rallis.Tube

end BMSZ.Theory.GoodIntegral
