import CombUnipotent.Analysis.OpenCellClosureTensorLimit

/-! # Weak and strong convergence on the tensor completion -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
open UniformSpace

variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F]

variable {T : ℕ → F →L[ℂ] F} {R : F →L[ℂ] F}

theorem right_weak
    (h : ∀ y, ∀ L : F →L[ℂ] ℂ, Tendsto (fun n ↦ L (T n y)) atTop (𝓝 (L (R y))))
    (z : CompletedTensor E F) (L : CompletedTensor E F →L[ℂ] ℂ) :
    Tendsto (fun n ↦ L (right E (T n) z)) atTop (𝓝 (L (right E R z))) := by
  let p := (normSeminorm ℂ ℂ).comp L.toLinearMap
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [← map_sub]
  apply right_limit h (p := p) L.continuous.norm _ z
  intro x y
  let f : F →L[ℂ] CompletedTensor E F := ⟨CompletedTensor.pure x,
    continuous_pureTensor.comp (continuous_const.prodMk continuous_id)⟩
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp (h y (L.comp f)))
  change Tendsto (fun n ↦ ‖L (pureTensor x (T n y) - pureTensor x (R y))‖) atTop (𝓝 0)
  simp only [map_sub]
  exact he

theorem right_strong (h : ∀ y, Tendsto (fun n ↦ T n y) atTop (𝓝 (R y)))
    (z : CompletedTensor E F) :
    Tendsto (fun n ↦ right E (T n) z) atTop (𝓝 (right E R z)) := by
  rw [CompletedTensor.polynormable.withSeminorms.tendsto_nhds]
  rintro ⟨p,hp⟩ ε hε
  have h₀ (x : E) (y : F) : Tendsto
      (fun n ↦ p (pureTensor x (T n y) - pureTensor x (R y))) atTop (𝓝 0) := by
    have ht : Continuous (fun w ↦ p (pureTensor x w - pureTensor x (R y))) :=
      hp.comp ((continuous_pureTensor.comp
        (continuous_const.prodMk continuous_id)).sub continuous_const)
    exact (ht.tendsto' _ _ (by simp : p (pureTensor x (R y) - pureTensor x (R y)) = 0)).comp (h y)
  exact (right_limit (fun y L ↦ (L.continuous.tendsto _).comp (h y)) hp h₀ z).eventually
    (gt_mem_nhds hε)

theorem right_continuous {K : Type*} [TopologicalSpace K] [FirstCountableTopology K]
    {S : K → F →L[ℂ] F} (h : ∀ y, Continuous fun k ↦ S k y)
    (z : CompletedTensor E F) : Continuous fun k ↦ right E (S k) z := by
  rw [continuous_iff_continuousAt]
  intro k
  apply tendsto_iff_seq_tendsto.mpr
  exact fun x hx ↦ right_strong (T := S ∘ x)
    (fun y ↦ ((h y).tendsto _).comp hx) z

end Closure
end BMSZ.Analysis.OpenCell
