import CombUnipotent.Analysis.OpenCellClosureComparison
import CombUnipotent.Analysis.TensorQuotientBasis

/-! # Uniform control of one tensor factor from weakly bounded orbits -/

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

def right (E : Type*) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    (T : F →L[ℂ] F) := CompletedTensor.map (ContinuousLinearMap.id ℂ E) T

omit [IsUniformAddGroup F] [PolynormableSpace ℂ F] [FirstCountableTopology F]
  [CompleteSpace F] [PolynormableSpace ℂ E] [IsTopologicalAddGroup E] in
theorem right_pure (T : F →L[ℂ] F) (x : E) (y : F) :
    right E T (pureTensor x y) = pureTensor x (T y) := CompletedTensor.map_pure _ _ _ _

theorem right_uniform {T : ℕ → F →L[ℂ] F}
    (h : ∀ y, ∀ L : F →L[ℂ] ℂ, ∃ C : ℝ, ∀ n, ‖L (T n y)‖ ≤ C)
    {p : Seminorm ℂ (CompletedTensor E F)} (hp : Continuous p) :
    ∃ q : Seminorm ℂ (CompletedTensor E F), Continuous q ∧
      ∀ n z, p (right E (T n) z) ≤ q z := by
  have := frechet_baire F
  have h₀ : {z : E × F | p (pureTensor z.1 z.2) < 1} ∈ 𝓝 (0,0) :=
    ((hp.comp continuous_pureTensor).continuousAt (x := (0,0))).preimage_mem_nhds
      (gt_mem_nhds (show p (pureTensor 0 0) < (1:ℝ) by simp [pureTensor]))
  obtain ⟨⟨r,s⟩,⟨hr,hs⟩,hm⟩ := ((PolynormableSpace.hasBasis_zero_ball ℂ E).prod_nhds
    (PolynormableSpace.hasBasis_zero_ball ℂ F)).mem_iff.mp h₀
  let t := fun n ↦ s.comp (T n).toLinearMap
  have hb : BddAbove (Set.range t) := by
    rw [Seminorm.bddAbove_range_iff]
    intro y
    obtain ⟨C,hC⟩ := Kernel.weak_bound (fun n ↦ T n y) (h y) s hs
    exact ⟨C,Set.forall_mem_range.mpr hC⟩
  let u : Seminorm ℂ F := ⨆ n, t n
  have hu : Continuous u := by
    unfold u
    rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup t (fun n ↦ hs.comp (T n).continuous) hb
  refine ⟨tensorGauge hr hu,continuous_tensorGauge hr hu,fun n z ↦ ?_⟩
  refine Completion.induction_on z (isClosed_le (hp.comp (right E (T n)).continuous)
    (continuous_tensorGauge hr hu)) ?_
  intro w
  rw [tensorGauge,completedGauge_coe]
  let R : Projective E F →L[ℂ] CompletedTensor E F := (right E (T n)).comp Completion.toComplL
  change (p.comp R.toLinearMap) w ≤ _
  apply Projective.le_gauge_of_unit _ w
  intro x y hx hy
  change p (right E (T n) (pureTensor x y)) < 1
  rw [right_pure]
  exact hm (a := (x,T n y)) ⟨r.mem_ball_zero.mpr hx,
    s.mem_ball_zero.mpr (((le_ciSup hb n) y).trans_lt hy)⟩

end Closure
end BMSZ.Analysis.OpenCell
