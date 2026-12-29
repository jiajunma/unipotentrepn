import CombUnipotent.Analysis.NativeRallisDilationGlobal
import CombUnipotent.Analysis.OpenCellCompactCayleyCurves

/-! # The lower left block measures displacement from a plane stabilizer -/

noncomputable section
namespace BMSZ.Analysis.StarExact.Dilation
open Filter Topology MeasureTheory
open scoped Classical

open OpenCell OpenCell.Compact ContinuousLinearMap
variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (e : (X × X) ≃L[ℝ] W)

def topBlock : (W →L[ℝ] W) →L[ℝ] (X →L[ℝ] X) :=
  ((compL ℝ X W X) ((fst ℝ X X).comp e.symm.toContinuousLinearMap)).comp
    ((compL ℝ X W W).flip (e.toContinuousLinearMap.comp (inl ℝ X X)))

def offBlock : (W →L[ℝ] W) →L[ℝ] (X →L[ℝ] X) :=
  ((compL ℝ X W X) ((snd ℝ X X).comp e.symm.toContinuousLinearMap)).comp
    ((compL ℝ X W W).flip (e.toContinuousLinearMap.comp (inl ℝ X X)))

theorem off_zero {T : W →L[ℝ] W} (h : offBlock e T = 0) (x : X) :
    T (e (x,0)) = e (topBlock e T x,0) := by
  apply e.symm.injective
  rw [e.symm_apply_apply]
  exact Prod.ext rfl (DFunLike.congr_fun h x)

theorem off_mul {T : W →L[ℝ] W} (h : offBlock e T = 0) (L : W →L[ℝ] W) :
    offBlock e (L * T) = offBlock e L * topBlock e T := by
  ext x
  change (e.symm (L (T (e (x,0))))).2 = (e.symm (L (e (topBlock e T x,0)))).2
  rw [off_zero e h]

theorem stable_cayley [FiniteDimensional ℝ W] (V : Submodule ℝ (W →L[ℝ] W)) :
    ∀ᶠ z : V in 𝓝 0, offBlock e z.val = 0 → offBlock e (Cayley.chart z.val) = 0 := by
  have h : Continuous (fun z : V ↦ 1-(2:ℝ)⁻¹ • z.val) := by fun_prop
  filter_upwards [(Units.isOpen.preimage h).mem_nhds (x := 0) (by simp)] with z hz
  intro he
  let L := e.toContinuousLinearMap.comp (inl ℝ X X)
  let A := L.toLinearMap.range
  have hu : ∀ w ∈ A, ((2:ℝ)⁻¹ • z.val) w ∈ A := by
    rintro _ ⟨x,rfl⟩
    exact A.smul_mem _ ⟨_,(off_zero e he x).symm⟩
  ext x
  obtain ⟨y,hy⟩ := Cayley.stable A hu hz (e (x,0)) ⟨x,rfl⟩
  change (e.symm (Cayley.forward ((2:ℝ)⁻¹ • z.val) (e (x,0)))).2 = 0
  change e (y,0) = _ at hy
  rw [← hy,e.symm_apply_apply]

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  {T : K →* (W →L[ℝ] W)} {S : Subgroup K}

omit [IsTopologicalGroup K] in
theorem off_bound (hc : Continuous T) (he : ∀ k, k ∈ S ↔ offBlock e (T k) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : K, ∀ m : S,
      ‖offBlock e (T (k*m.val))‖ ≤ C * ‖offBlock e (T k)‖ := by
  obtain ⟨C,h⟩ := (isCompact_range ((topBlock e).continuous.comp hc).norm).bddAbove
  have hb (a) : ‖topBlock e (T a)‖ ≤ C := h ⟨a,rfl⟩
  refine ⟨C,(norm_nonneg _).trans (hb 1),fun k m ↦ ?_⟩
  rw [map_mul,off_mul e ((he _).mp m.prop),mul_comm C]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _))

end BMSZ.Analysis.StarExact.Dilation
