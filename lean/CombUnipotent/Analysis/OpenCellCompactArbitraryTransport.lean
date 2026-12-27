import CombUnipotent.Analysis.OpenCellCompactArbitraryCommute

/-! # Orthogonal transport of isotropic embeddings of arbitrary dimension -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace CompactFlags
variable {E D I : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
variable {a : I → E →ₗ[ℝ] E} {b : I → D →ₗ[ℝ] D}
  (M : Hyperbolic.Space b) (hR : ∀ x y, ⟪M.R x,M.R y⟫_ℝ = ⟪x,y⟫_ℝ)
  (l w : E →ₗᵢ[ℝ] D) (hl : ∀ x y, M.form (l x) (l y) = 0)
  (hw : ∀ x y, M.form (w x) (w y) = 0)


include hR hl hw in
theorem orthogonal_transport (ha : ∀ i x, l (a i x) = b i (l x))
    (hb : ∀ i x, w (a i x) = b i (w x)) :
    ∃ k : D ≃ₗᵢ[ℝ] D, (∀ x, ∃ y, k (l x) = w y) ∧
      (∀ i x, k (b i x) = b i (k x)) ∧ ∀ x, k (M.R x) = M.R (k x) := by
  obtain ⟨L,hi,he,hp,hc⟩ := extension _ _
    (transportPartial_inverse M hR l w hl hw) (transportPartial_inverse M hR w l hw hl)
    (transportPartial_inner M l w)
  have hx (x) : transportPartial M w l (transportPartial M l w (l x)) = l x := by
    rw [transportPartial_left M hR l hl,transportPartial_left M hR w hw]
  obtain ⟨k,hk,hb'⟩ := polar l L (fun x ↦ hp _ (hx x)) hi
  refine ⟨k,fun x ↦ ?_,fun i ↦ ?_,?_⟩
  · obtain ⟨y,hy⟩ := hk x
    exact ⟨y,hy.trans ((he _ (hx y)).trans (transportPartial_left M hR l hl w y))⟩
  · obtain ⟨j,hj⟩ := M.transpose i
    have h (u : I) := hc (b u) (transportPartial_op M hR l w hl ha hb u)
      (transportPartial_op M hR w l hw hb ha u)
    exact hb' _ _ hj (h i) (h j)
  · have h := hc M.R.toLinearMap (transportPartial_rotate M hR l w hl)
      (transportPartial_rotate M hR w l hw)
    apply hb' M.R.toLinearMap (M.sign • M.R.toLinearMap) _ h
    · intro x
      rw [LinearMap.smul_apply,map_smul,h,LinearMap.smul_apply]
    · intro x y
      change ⟪x,M.R y⟫_ℝ = ⟪M.sign • M.R x,y⟫_ℝ
      rw [real_inner_smul_left,real_inner_comm (M.R y),M.flip,real_inner_comm y]

include hR hl in
theorem take_arbitrary (ha : ∀ i x, l (a i x) = b i (l x)) {u : E →ₗ[ℝ] D}
    (hu : ∀ i x, u (a i x) = b i (u x)) (hi : Function.Injective u)
    (hz : ∀ x y, M.form (u x) (u y) = 0) :
    ∃ k : D ≃ₗᵢ[ℝ] D, (∀ x, ∃ y, k (l x) = u y) ∧
      (∀ i x, k (b i x) = b i (k x)) ∧ ∀ x, k (M.R x) = M.R (k x) := by
  obtain ⟨w,hw,h'⟩ := normalize ha M.transpose hu hi
  have ht (x y) : M.form (w x) (w y) = 0 := by
    obtain ⟨x',e⟩ := h' x
    obtain ⟨y',e'⟩ := h' y
    rw [e,e',hz]
  obtain ⟨k,hk,hc,hr⟩ := orthogonal_transport M hR l w hl ht ha hw
  refine ⟨k,fun x ↦ ?_,hc,hr⟩
  obtain ⟨y,he⟩ := hk x
  rw [he]
  exact h' y

end CompactFlags

end Compact
end BMSZ.Analysis.OpenCell
