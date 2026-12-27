import CombUnipotent.Analysis.OpenCellCompactExtensionCoordinates

/-! # Retracting ambient matrices onto local product coordinates -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set (ℝ → H)}
  {u : E → H}
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : H → ℂ}
open Asymptotics
variable [CompleteSpace E] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {R : H →* A}

omit [IsTopologicalGroup H] in
theorem MatrixFrame.retract (S : MatrixFrame R u) (hR : Continuous R)
    (hu : Continuous u) (h0 : u 0 = 1) (hs : ContDiff ℝ ∞ (R ∘ u)) :
    ∃ v : A → E, v 1 = 0 ∧ ContDiffAt ℝ ∞ v 1 ∧
      ∀ᶠ h in 𝓝 1, u (v (R h)) = h := by
  let a := S.proj ∘ R
  let f := a ∘ u
  let w := S.tangent.localInverse f S.rank 0
  have hw : ContDiffAt ℝ ∞ w (f 0) := by
    let U := S.tangent.toOpenPartialHomeomorph f
    have hi : 0 ∈ U.source := S.tangent.mem_toOpenPartialHomeomorph_source
    apply U.contDiffAt_symm (f₀' := S.rank) (U.map_source hi)
    · rw [U.left_inv hi]
      exact S.tangent.hasFDerivAt
    · rw [U.left_inv hi]
      exact (S.proj.contDiff.comp hs).contDiffAt
  have he : f 0 = S.proj 1 := by simp only [f,a,Function.comp_apply,h0,map_one]
  have hz : w (S.proj 1) = 0 := he ▸ S.tangent.localInverse_apply_image
  have hc : ContDiffAt ℝ ∞ (w ∘ S.proj) 1 :=
    (show ContDiffAt ℝ ∞ w (S.proj 1) from he ▸ hw).comp _ S.proj.contDiff.contDiffAt
  refine ⟨w ∘ S.proj,hz,hc,?_⟩
  have ha : Tendsto a (𝓝 1) (𝓝 (f 0)) := by
    rw [he,← map_one R]
    exact S.proj.continuous.continuousAt.comp hR.continuousAt
  obtain ⟨s,hs',hi⟩ := S.local_inj
  have ht : Tendsto (u ∘ w ∘ a) (𝓝 1) (𝓝 1) :=
    (hu.tendsto' _ _ h0).comp (S.tangent.localInverse_tendsto.comp ha)
  filter_upwards [ht hs',hs',ha.eventually S.tangent.eventually_right_inverse]
    with h hu' hh h'
  exact hi hu' hh h'

omit [CompleteSpace E] [IsTopologicalGroup H] in
theorem Product.matrix (h : Product V u) (hd : ∀ d ∈ V, ContDiff ℝ ∞ (R ∘ d)) :
    ContDiff ℝ ∞ (R ∘ u) ∧ ContDiff ℝ ∞ (fun z ↦ R (u z)⁻¹) := by
  induction h with
  | unit => exact ⟨contDiff_const,contDiff_const⟩
  | @step u hu d hs hv a ih =>
    simp only [Function.comp_def,mul_inv_rev,map_mul]
    have he (t : ℝ) : (d t)⁻¹ = d (-t) := by
      rw [inv_eq_of_mul_eq_one_right (by rw [← hs.add,add_neg_cancel,hs.zero] : d t*d (-t)=1)]
    simp_rw [he]
    exact ⟨ih.1.mul ((hd _ hv).comp a.contDiff),((hd _ hv).comp a.contDiff.neg).mul ih.2⟩

end Extension
end Compact
end BMSZ.Analysis.OpenCell
