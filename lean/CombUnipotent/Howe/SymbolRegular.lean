import CombUnipotent.Annihilator.WeightPairing
import CombUnipotent.Annihilator.RegularShift
import CombUnipotent.Annihilator.Powers

/-! # Tangent directions at a regular Cartan form in the full dual -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module LieAlgebra
open scoped Classical

namespace Flag.Roots
variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem dualElement_onto (K : D.InvariantForm) : Function.Surjective (R.dualElement K) := by
  have hi : Function.Injective (R.dualElement K) := by
    intro μ ν e
    ext H
    rw [← R.dualElement_apply K μ,← R.dualElement_apply K ν,e]
  have hf : finrank ℂ B.Weight = finrank ℂ B.h := by simp [Flag.Weight]
  exact (LinearEquiv.ofInjectiveOfFinrankEq (R.dualElement K) hi hf).surjective

theorem regular_spans (μ : B.Weight) (hr : R.RegularWeight μ)
    (U : Submodule ℂ (Dual ℂ D.L))
    (hh : ∀ ν : B.Weight, ν.comp R.cartanProjection ∈ U)
    (hy : ∀ y : D.L, (μ.comp R.cartanProjection).comp (ad ℂ D.L y) ∈ U) :
    U = ⊤ := by
  obtain ⟨K⟩ := D.invariant_form B.reductive
  let H := R.dualElement K μ
  let W := U.comap K.form.toLinearMap
  have hc (T : B.h) : T.val ∈ W := by
    obtain ⟨ν,rfl⟩ := R.dualElement_onto K T
    change K.form (R.dualElement K ν).val ∈ U
    rw [show K.form (R.dualElement K ν).val = ν.comp R.cartanProjection from
      LinearMap.ext (R.dualElement_form K ν)]
    exact hh ν
  have ht (y : D.L) : ⁅H.val,y⁆ ∈ W := by
    have he : K.form ⁅H.val,y⁆ = (μ.comp R.cartanProjection).comp (ad ℂ D.L y) := by
      ext v
      rw [K.bracket,R.dualElement_form]
      rfl
    change K.form ⁅H.val,y⁆ ∈ U
    rw [he]
    exact hy y
  have hn (a : R.positive) : a.val H ≠ 0 := by
    obtain ⟨c,hc⟩ := R.coroot_form K a
    exact right_ne_zero_of_mul ((hc μ) ▸ hr _ a.prop)
  have hw : ⊤ ≤ W := by
    rw [← R.triangular_span]
    apply sup_le
    · have hb : W.comap B.b.incl.toLinearMap = ⊤ := by
        apply R.borel_span _ hc
        intro a y he
        have h := ht y.val
        rw [he.2 H] at h
        exact (W.smul_mem_iff (hn a)).mp h
      intro x hx
      exact (show (⟨x,hx⟩ : B.b) ∈ W.comap B.b.incl.toLinearMap by rw [hb]; trivial)
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    have h := ht (R.negative a)
    rw [(R.negative_root a).2 H,LinearMap.neg_apply] at h
    exact (W.smul_mem_iff (neg_ne_zero.mpr (hn a))).mp h
  apply top_unique
  intro f _
  obtain ⟨x,rfl⟩ := K.form.surjective f
  exact hw (Submodule.mem_top (x := x))

end Flag.Roots
end BMSZ.Counting.Continuation.AV
