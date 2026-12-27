import CombUnipotent.Analysis.CartanTangentAction

/-! # Compact paths by ordinary matrix exponentials -/

noncomputable section
namespace BMSZ.Analysis.Polar.Tangent
open RootDensity Matrix Set

variable {R : Signature} {m : ℕ} {G B : Type*} [Group G] [TopologicalSpace G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {K : Subgroup G}

open NormedSpace

variable (T : Frame R m K B)

def Frame.Exponentiates : Prop :=
  ∀ w ∈ compact R m, ∃ k : K, T.rep k = exp (T.Φ w)

theorem smooth_exp : ContDiff ℝ 1 (exp : B → B) := by
  have h : AnalyticOnNhd ℝ (exp : B → B) univ :=
    fun x _ ↦ exp_analytic x
  exact h.contDiff

theorem exp_inv (x : B) : exp x * exp (-x) = 1 := by
  let +nondep : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  rw [← exp_add_of_commute (Commute.refl x).neg_right,add_neg_cancel,exp_zero]

def Frame.arc [CompactSpace K] (he : T.Exponentiates)
    (a : Angular R m →ₗ[ℝ] Space R m) (ha : ∀ u, a u ∈ compact R m) : T.Arc a := by
  choose f hf using fun u ↦ he _ (ha u)
  let d := LinearMap.toContinuousLinearMap (T.Φ.comp a)
  have h : T.rep ∘ f = exp ∘ d := funext hf
  have hc : ContDiff ℝ 1 (T.rep ∘ f) := h.symm ▸ smooth_exp.comp d.contDiff
  have hi : Function.Injective T.rep := fun _ _ h ↦ Subtype.ext (T.faithful h)
  refine ⟨f,?_,?_,hc,?_,?_⟩
  · have hr : Continuous T.rep := T.continuous.comp continuous_subtypeVal
    exact ((hr.isClosedEmbedding hi).isEmbedding.continuous_iff).mpr hc.continuous
  · apply hi
    rw [hf,map_zero,map_zero,exp_zero,map_one]
  · have h' : (fun x ↦ T.rep (f x)⁻¹) = (T.rep ∘ f) ∘ Neg.neg := by
      funext x
      have he' : f x * f (-x) = 1 := by
        apply hi
        rw [map_mul,hf,hf,map_neg,map_neg,exp_inv,map_one]
      exact congrArg T.rep (inv_eq_of_mul_eq_one_right he')
    rw [h']
    exact (hc.differentiable one_ne_zero).comp differentiable_id.neg
  intro u
  have hd : HasFDerivAt exp (1 : B →L[ℝ] B) (d 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  rw [h,(hd.comp 0 d.hasFDerivAt).fderiv]
  rfl

end BMSZ.Analysis.Polar.Tangent
