import CombUnipotent.Analysis.OpenCellGeometryKernelChart

/-! # Constructing compact vector sections from scalar bundle patches -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology Real
open scoped NNReal SchwartzMap

open ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] [PolynormableSpace ℂ E] [CompleteSpace E] [T2Space E]
  [FirstCountableTopology E]

variable {F Y Y₀ I : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F]
  [TopologicalSpace Y₀] {pr : Y → Y₀} {ev : Y → F →L[ℂ] ℂ}

/-- Coordinates are global functions with irrelevant values off a chart.
The factor α includes a smooth cutoff and the scalar transition factor.
A bump is one on a smaller open set. No partition of unity is assumed. -/
structure Atlas (pr : Y → Y₀) (ev : Y → F →L[ℂ] ℂ)
    (I V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  z : I → Y₀ → V
  lift : I → V → Y
  α : I → Y → ℂ
  cutoff : I → Y₀ → ℂ
  test : I → V → ℂ
  bump : I → Y₀ → ℂ
  scalar : ∀ i (f : 𝓢(V,ℂ)), ∃ u : F, ∀ y, ev y u = α i y * f (z i (pr y))
  separate : ∀ f g, (∀ y, ev y f = ev y g) → f = g
  retract : ∀ i y, cutoff i y ≠ 0 → pr (lift i (z i y)) = y
  test_smooth : ∀ i, ContDiff ℝ ∞ (test i)
  test_compact : ∀ i, HasCompactSupport (test i)
  bump_eq : ∀ i y, bump i y = cutoff i y * test i (z i y)
  bump_smooth : ∀ i j, ContDiff ℝ ∞ (fun x ↦ bump i (pr (lift j x)))
  cover : ∀ y, ∃ i, ∀ᶠ v in 𝓝 y, bump i v = 1

namespace Atlas
variable (P : Atlas pr ev I V)

/-- Smooth vector sections are used only via their scalarizations. -/
structure Section (P : Atlas pr ev I V) (s : Y → E) : Prop where
  continuous : ∀ i, Continuous (fun x ↦ s (P.lift i x))
  smooth : ∀ i (L : E →L[ℂ] ℂ), ContDiff ℝ ∞ (fun x ↦ L (s (P.lift i x)))
  transition : ∀ i y, P.α i y • s (P.lift i (P.z i (pr y))) = P.cutoff i (pr y) • s y

variable [IsUniformAddGroup F] [ContinuousSMul ℂ F] [FirstCountableTopology F]
  [CompleteSpace F] [CompleteSpace 𝓢(V,ℂ)]
  {s : Y → E} {T : Y → CompletedTensor E F →L[ℂ] E}
  (he : ∀ y x f, T y (pureTensor x f) = ev y f • x)

include he in
theorem patch (hs : P.Section s) (i : I)
    (r : Y₀ → ℂ) (hr : ContDiff ℝ ∞ (fun x ↦ r (pr (P.lift i x)))) :
    ∃ w, ∀ y, T y w = (P.bump i (pr y) * r (pr y)) • s y := by
  let a (x) := P.test i x * r (pr (P.lift i x))
  let u (x) := a x • s (P.lift i x)
  have ha : ContDiff ℝ ∞ a := (P.test_smooth i).mul hr
  have hc : Continuous u := ha.continuous.smul (hs.continuous i)
  have hsup : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact (P.test_compact i) fun x hx ↦
      subset_tsupport _ (fun h ↦ hx (by simp [u,a,h]))
  have hd (L : E →L[ℂ] ℂ) : ContDiff ℝ ∞ (L ∘ u) := by
    simp only [Function.comp_def,u,map_smul,smul_eq_mul]
    exact ha.mul (hs.smooth i L)
  obtain ⟨D,hD⟩ := chart_map ev P.separate (P.z i ∘ pr) (P.α i) (P.scalar i)
  obtain ⟨w,hw⟩ := local_lift hc hsup hd D T (P.z i ∘ pr) (P.α i)
    (fun y v f ↦ by rw [he,hD])
  refine ⟨w,fun y ↦ ?_⟩
  rw [hw,Function.comp_apply,P.bump_eq]
  unfold u a
  rw [smul_comm (P.α i y),hs.transition,smul_smul,mul_comm _ (P.cutoff i (pr y))]
  by_cases h : P.cutoff i (pr y) = 0
  · simp [h]
  rw [P.retract i _ h,mul_assoc]

end Atlas
end BMSZ.Analysis.OpenCell.Kernel
