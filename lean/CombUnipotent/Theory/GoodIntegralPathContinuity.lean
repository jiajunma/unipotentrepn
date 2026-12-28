import CombUnipotent.Theory.GoodIntegralPathLift

/-! # Automatic continuity in the Fréchet topology of scalar sections -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open ContDiff

variable {K : Type} [TopologicalSpace K] [Group K] [IsTopologicalGroup K]

variable {C : CompactCoordinates K} {f : K → ℝ → ℂ} {P : Subgroup K} {a : P → ℂ}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E]
  {l : E →L[ℂ] C(K,ℂ)}

theorem Joint.at_zero {z : ℝ → E} (h : Joint C (fun k t ↦ l (z t) k))
    (hi : Function.Injective l) (hl : FullScalar l P a (Extension.smooth {d | Direction d})) :
    ContinuousAt z 0 := by
  have ht (p : P) (k : K) (t : ℝ) :
      l (z t) (p.val*k) = a p * l (z t) k :=
    ((hl (l (z t))).mp (Set.mem_range_self _)).2 p k
  obtain ⟨T,hT⟩ := h.time_regular.lifted (value_test h ht) hi hl
  have hv : Tendsto (fun t ↦ T (primitive t)) (𝓝 0) (𝓝 0) :=
    (T.continuous.tendsto' _ _ (map_zero T)).comp primitive_zero
  have he : Tendsto (fun t ↦ T (primitive t) + z 0) (𝓝 0) (𝓝 (z 0)) := by
    simpa only [zero_add] using hv.add (tendsto_const_nhds (x := z 0))
  apply he.congr'
  have hm : Segment ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hm] with t ht
  apply hi
  ext k
  rw [map_add]
  change l (T (primitive t)) k + l (z 0) k = l (z t) k
  rw [hT,h.recover k ht,sub_add_cancel]

theorem Joint.at_time_zero {z : ℝ → E} (h : Joint C (fun k t ↦ l (z t) k))
    (hi : Function.Injective l) (hl : FullScalar l P a (Extension.smooth {d | Direction d})) :
    ∃ y, ∀ k, HasDerivAt (fun t ↦ l (z t) k) (l y k) 0 := by
  have ht (p : P) (k : K) (t : ℝ) :
      l (z t) (p.val*k) = a p * l (z t) k :=
    ((hl (l (z t))).mp (Set.mem_range_self _)).2 p k
  obtain ⟨T,hT⟩ := h.time_regular.lifted (value_test h ht) hi hl
  let t : ↥Segment := ⟨0,by constructor <;> norm_num⟩
  refine ⟨T (ContinuousMap.evalCLM ℂ t),fun k ↦ ?_⟩
  rw [hT]
  exact h.time_derivative k 0

end Directional

end BMSZ.Theory.GoodIntegral
