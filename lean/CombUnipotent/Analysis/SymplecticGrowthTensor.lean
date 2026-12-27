import CombUnipotent.Analysis.SymplecticGrowthOscillator
import CombUnipotent.Analysis.OpenCellClosureTensor

/-! # Uniform moderate growth through completed tensors and Hausdorff quotients -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

namespace RadialGrowth
open scoped NNReal


open OpenCell.Closure UniformSpace

variable {G : Type*} {w : G → ℝ} {E F : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [IsUniformAddGroup F] [PolynormableSpace ℂ F]
  {a : G → F →L[ℂ] F}

theorem Uniform.right_tensor (h : Uniform w a) (hw : ∀ g, 0 < w g)
    (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] :
    Uniform w (fun g ↦ right E (a g)) := by
  intro p hp
  have h₀ : {z : E × F | p (pureTensor z.1 z.2) < 1} ∈ 𝓝 (0,0) :=
    ((hp.comp continuous_pureTensor).continuousAt (x := (0,0))).preimage_mem_nhds
      (gt_mem_nhds (show p (pureTensor 0 0) < (1:ℝ) by simp [pureTensor]))
  obtain ⟨⟨r,s⟩,⟨hr,hs⟩,hm⟩ := ((PolynormableSpace.hasBasis_zero_ball ℂ E).prod_nhds
    (PolynormableSpace.hasBasis_zero_ball ℂ F)).mem_iff.mp h₀
  obtain ⟨k,q,hq,hb⟩ := h s hs
  refine ⟨k,tensorGauge hr hq,continuous_tensorGauge hr hq,fun g z ↦ ?_⟩
  have ha : 0 < w g ^ k := pow_pos (hw g) _
  let c : ℂ := ((w g ^ k : ℝ) : ℂ)⁻¹
  have he : ‖c‖ = (w g ^ k)⁻¹ := by
    rw [show c = ((w g ^ k : ℝ) : ℂ)⁻¹ from rfl,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le]
  rw [← inv_mul_le_iff₀ ha,← he,← map_smul_eq_mul]
  refine Completion.induction_on z (isClosed_le
    (hp.comp ((right E (a g)).continuous.const_smul c)) (continuous_tensorGauge hr hq)) ?_
  intro y
  rw [tensorGauge,completedGauge_coe]
  let R : Projective E F →L[ℂ] CompletedTensor E F :=
    c • (right E (a g)).comp Completion.toComplL
  change (p.comp R.toLinearMap) y ≤ _
  apply Projective.le_gauge_of_unit _ y
  intro x z hx hz
  change p (c • right E (a g) (pureTensor x z)) < 1
  rw [right_pure]
  change p (c • (CompletedTensor.pure x) (a g z)) < 1
  rw [← map_smul]
  apply hm (a := (x,c • a g z))
  refine ⟨r.mem_ball_zero.mpr hx,s.mem_ball_zero.mpr ?_⟩
  rw [map_smul_eq_mul,he,inv_mul_lt_one₀ ha]
  exact (hb g z).trans_lt (mul_lt_of_lt_one_right ha hz)

omit [PolynormableSpace ℂ F] [PolynormableSpace ℂ E] [IsUniformAddGroup F]
  [IsTopologicalAddGroup E] in
theorem Uniform.transfer (h : Uniform w a) (f : F →L[ℂ] E) (hf : Function.Surjective f)
    {b : G → E →L[ℂ] E} (he : ∀ g x, f (a g x) = b g (f x)) : Moderate w b := by
  intro u p hp
  obtain ⟨x,rfl⟩ := hf u
  obtain ⟨k,q,_,hb⟩ := h (p.comp f.toLinearMap) (hp.comp f.continuous)
  refine ⟨k,q x,fun g ↦ ?_⟩
  rw [← he,mul_comm]
  exact hb g x

end RadialGrowth
end BMSZ.Analysis.Symplectic
