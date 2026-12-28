import CombUnipotent.Theory.GoodDoubleMomentSlices

/-! # Weighted Fubini and the error of a simultaneous cut-off -/

noncomputable section

namespace BMSZ.Theory.GoodDoubleMoment
open Analysis MeasureTheory
open scoped Classical

variable {X Y H G : Type} [MeasurableSpace H] [MeasurableSpace G]
    [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    {dh : Measure H} {dg : Measure G} {K : H × G → Pairing X Y}
    {t : H × G → ℝ} (M : All dh dg t K)

include M in
theorem orders [SFinite dh] [SFinite dg] (x : X) (y : Y) :
    (∫ h, ∫ g, (Real.exp (t (h,g)) : ℂ) * K (h,g) x y ∂dg ∂dh) =
    ∫ g, ∫ h, (Real.exp (t (h,g)) : ℂ) * K (h,g) x y ∂dh ∂dg := by
  obtain ⟨h⟩ := M.joint
  exact (integral_prod _ (h.complex x y)).symm.trans (integral_prod_symm _ (h.complex x y))

theorem cutoff (W : Weighted (dh.prod dg) t K)
    (ht : Measurable t) (x : X) (y : Y) (hi : Integrable (fun z ↦ K z x y) (dh.prod dg))
    {s : Set (H × G)} (hs : MeasurableSet s) {r : ℝ} (hr : ∀ z ∉ s, r ≤ t z) :
    ‖(∫ z, K z x y ∂dh.prod dg) - ∫ z in s, K z x y ∂dh.prod dg‖ ≤
      Real.exp (-r) * (W.estimate.c * W.estimate.p x * W.estimate.q y) := by
  rw [← integral_add_compl hs hi,add_sub_cancel_left]
  have h := W.estimate.tail ht zero_le_one x y r
  simp only [neg_mul,one_mul] at h
  refine (norm_integral_le_integral_norm _).trans (le_trans ?_ h)
  exact setIntegral_mono_set hi.norm.integrableOn
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.Eventually.of_forall fun z hz ↦ hr z hz)

end BMSZ.Theory.GoodDoubleMoment
