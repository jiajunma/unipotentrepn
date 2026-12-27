import CombUnipotent.Analysis.OpenCellClosureTensor

/-! # Passage of operator sequences through completed projective tensors -/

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

theorem right_limit {T : ℕ → F →L[ℂ] F} {R : F →L[ℂ] F}
    (h : ∀ y, ∀ L : F →L[ℂ] ℂ, Tendsto (fun n ↦ L (T n y)) atTop (𝓝 (L (R y))))
    {p : Seminorm ℂ (CompletedTensor E F)} (hp : Continuous p)
    (h₀ : ∀ (x : E) (y : F), Tendsto
      (fun n ↦ p (pureTensor x (T n y) - pureTensor x (R y))) atTop (𝓝 0))
    (z : CompletedTensor E F) :
    Tendsto (fun n ↦ p (right E (T n) z - right E R z)) atTop (𝓝 0) := by
  obtain ⟨q,hq,hb⟩ := right_uniform (T := T) (fun y L ↦ by
    obtain ⟨C,hC⟩ := (h y L).norm.bddAbove_range
    exact ⟨C,Set.forall_mem_range.mp hC⟩) hp
  let L (n) := right E (T n) - right E R
  have ha (w : Projective E F) :
      Tendsto (fun n ↦ p (L n (w : CompletedTensor E F))) atTop (𝓝 0) := by
    induction w using Projective.induct with
    | h x y =>
      change Tendsto (fun n ↦ p (right E (T n) (pureTensor x y) -
        right E R (pureTensor x y))) atTop (𝓝 0)
      simpa only [right_pure] using h₀ x y
    | ha u w hu hw =>
      simp only [Completion.coe_add,map_add]
      exact squeeze_zero (fun _ ↦ apply_nonneg _ _) (fun n ↦ map_add_le_add p _ _)
        (by simpa using hu.add hw)
  change Tendsto (fun n ↦ p (L n z)) atTop (𝓝 0)
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (apply_nonneg _ _),fun ε hε ↦ ?_⟩
  have hc : Continuous (fun w ↦ q (z - w) + p (right E R (z - w))) :=
    (hq.comp (continuous_const.sub continuous_id)).add
      (hp.comp ((right E R).continuous.comp (continuous_const.sub continuous_id)))
  have hopen := isOpen_lt hc (continuous_const (y := ε/2))
  obtain ⟨w,hw⟩ := Completion.denseRange_coe.exists_mem_open hopen
    ⟨z, by simp [half_pos hε]⟩
  change q (z - w) + p (right E R (z - w)) < ε/2 at hw
  filter_upwards [(ha w).eventually (gt_mem_nhds (half_pos hε))] with n hn
  have ht : p (L n (z - w)) < ε/2 :=
    (map_sub_le_add p _ _).trans_lt ((add_le_add_left (hb n _) _).trans_lt hw)
  have eq := map_add_le_add p (L n (z-w)) (L n w)
  rw [← map_add,sub_add_cancel] at eq
  exact eq.trans_lt (by linarith)

end Closure
end BMSZ.Analysis.OpenCell
