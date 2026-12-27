import CombUnipotent.Analysis.OpenCellCompactQuadraticPair

/-! # Cyclic functionals control local character values -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
namespace Siegel
open ContinuousLinearMap
variable {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
namespace Datum
variable (D : Datum I U)

theorem cyclic_unit (F : D.levi →ₗ[ℝ] ℝ)
    (hc : ∀ A X : D.levi, IsUnit A.val → F (D.left A X) = F (D.right A X)) (Y X : D.levi) :
    F (D.left Y X) = F (D.right Y X) := by
  obtain ⟨t,ht,hu⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin)
    ((D.near_unit Y).filter_mono nhdsWithin_le_nhds)).exists
  have he := hc _ X hu
  have hx : D.left (D.eye+t • Y) X = X + t • D.left Y X := by
    apply Subtype.ext
    change (1+t • Y.val)*X.val = X.val + t • (Y.val*X.val)
    rw [add_mul,one_mul,smul_mul_assoc]
  have hy : D.right (D.eye+t • Y) X = X + t • D.right Y X := by
    apply Subtype.ext
    change X.val*(1+t • Y.val) = X.val + t • (X.val*Y.val)
    rw [mul_add,mul_one,mul_smul_comm]
  rw [hx,hy,map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  exact mul_left_cancel₀ ht (add_left_cancel he)

theorem local_pair (h : D.Central) (R : D.levi → D.levi → Prop)
    (hr : ∀ x : D.levi, IsUnit x.val → R x x)
    (hm : ∀ x y z w, R x y → R z w → R (D.left x z) (D.left y w))
    (hs : ∀ t : ℝ, 0 < t → R (t • D.eye) D.eye)
    (hc : ∀ A X : D.levi, IsUnit A.val → ∀ᶠ t : ℝ in 𝓝 0,
      R (D.eye+t • D.left A X) (D.eye+t • D.right A X)) :
    ∀ᶠ x in 𝓝 D.eye, R x D.eye := by
  let P := fun v : D.levi × D.levi ↦ R v.1 v.2
  have H : ∀ᶠ v in 𝓝 (D.eye,D.eye), P v := by
    apply Rays.neighborhood (D.eye,D.eye) D.pairMul P D.pair_left D.pair_right
      (hr _ isUnit_one) (fun _ _ ↦ hm _ _ _ _)
    intro L hL
    let F := L.comp (LinearMap.inl ℝ D.levi D.levi)
    have hdiag (X : D.levi) : L (X,X) = 0 :=
      hL _ ((D.near_unit X).mono (fun _ ht ↦ hr _ ht))
    have hdiff (X Y : D.levi) : L (X,Y) = F X - F Y := by
      have he : (X,Y) = (X,0)+(Y,Y)-(Y,0) := by ext <;> simp
      rw [he,map_sub,map_add,hdiag,add_zero]
      rfl
    have h₁ : F D.eye = 0 := by
      apply hL (D.eye,0)
      filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht
      change R (D.eye+t • D.eye) (D.eye+t • (0:D.levi))
      rw [smul_zero,add_zero]
      simpa only [add_smul,one_smul] using hs (1+t) (by linarith)
    have hcyc : F = 0 := by
      refine D.cyclic_zero h F h₁ (D.cyclic_unit F ?_)
      intro A X hu
      have he := hL (D.left A X,D.right A X) (hc A X hu)
      rw [hdiff,sub_eq_zero] at he
      exact he
    apply LinearMap.ext
    rintro ⟨X,Y⟩
    rw [hdiff,hcyc,LinearMap.zero_apply,LinearMap.zero_apply,sub_zero,LinearMap.zero_apply]
  exact (show Tendsto (fun x ↦ (x,D.eye)) (𝓝 D.eye) (𝓝 (D.eye,D.eye)) from
    (continuous_id.prodMk continuous_const).tendsto _).eventually H

end Datum
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
