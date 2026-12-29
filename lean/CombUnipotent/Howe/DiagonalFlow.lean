import CombUnipotent.Analysis.OpenCellClosureProductSmooth
import CombUnipotent.Analysis.OpenCellCompactOrbits

/-!
# Evaluating products of smooth operator curves

Strong continuity gives joint continuity by uniform boundedness
on a compact neighborhood. The two individual flows can then
be applied successively to a constant vector.
-/

noncomputable section
namespace BMSZ.Howe.Tensor
open Filter Topology Analysis Analysis.OpenCell Analysis.OpenCell.Closure
open scoped ContDiff

variable {G E : Type} [TopologicalSpace G] [LocallyCompactSpace G]
    [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]

theorem joint_evaluation {T : G → E →L[ℂ] E} (h : ∀ x, Continuous fun g ↦ T g x) :
    Continuous (fun z : G × E ↦ T z.1 z.2) := by
  have := frechet_baire E
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨U,hU,hu⟩ := exists_compact_mem_nhds z.1
  have := isCompact_iff_compactSpace.mp hU
  have he : Equicontinuous (fun g : U ↦ fun x ↦ T g x) :=
    (PolynormableSpace.banach_steinhaus (𝓕 := fun g : U ↦ T g)
      (fun x ↦ (isCompact_range ((h x).comp (show Continuous fun g : U ↦ g.val from continuous_subtypeVal))).isVonNBounded ℂ)
      ).equicontinuous
  have hd : Tendsto (fun t : G × E ↦ T t.1 z.2) (𝓝 z) (𝓝 (T z.1 z.2)) :=
    ((h z.2).comp continuous_fst).continuousAt
  refine hd.congr_uniformity ?_
  rw [tendsto_def]
  intro V hV
  filter_upwards [continuous_snd.continuousAt.eventually (he z.2 V hV),
    continuous_fst.continuousAt.preimage_mem_nhds hu] with q hq hm
  exact hq ⟨q.1,hm⟩

theorem joint_product {T : G → E →L[ℂ] E} (h : ∀ x, Continuous fun g ↦ T g x)
    {u : G → E} (hu : Continuous u) : Continuous fun g ↦ T g (u g) :=
  (joint_evaluation (T := T) h).comp (continuous_id.prodMk hu)

variable [T2Space E]

theorem product_curve {T R : ℝ → E →L[ℂ] E} (ht : Smooth T) (hr : Smooth R)
    (hm : ∀ a b x, T (a+b) x = T a (T b x)) (hn : ∀ a b x, R (a+b) x = R a (R b x)) :
    Smooth (fun t ↦ (T t).comp (R t)) := by
  have t := ht.flow (joint_evaluation (fun x ↦ Kernel.weak_smooth_continuous (ht x))) hm
  have r := hr.flow (joint_evaluation (fun x ↦ Kernel.weak_smooth_continuous (hr x))) hn
  intro x L
  have hc : ContDiff ℝ ∞ (fun s : ℝ ↦ s) := contDiff_id
  exact (((Generated.const x).act r hc).act t hc).smooth L

end BMSZ.Howe.Tensor
