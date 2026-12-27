import CombUnipotent.Analysis.OpenCellGeometryKernelLocal

/-! # Automatic continuity of scalar extension from a bundle chart -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology Real
open scoped NNReal SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def point (x : V) : 𝓢(V,ℂ) →L[ℂ] ℂ := by
  let P : 𝓢(V,ℂ) →ₗ[ℂ] ℂ := ⟨⟨fun f ↦ f x,fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩
  refine ⟨P,?_⟩
  apply continuous_of_continuousAt_zero P
  rw [ContinuousAt,map_zero,tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun f ↦ SchwartzMap.norm_le_seminorm ℂ f x)
    (((schwartz_withSeminorms ℂ V ℂ).continuous_seminorm (0,0)).tendsto' _ _ (map_zero _))

variable {F Y : Type*} [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [ContinuousSMul ℂ F] [FirstCountableTopology F] [CompleteSpace F]

/-- Given a scalar transition function, mere membership of all localized
Schwartz functions in the section model implies a continuous chart map. -/
theorem chart_map [CompleteSpace 𝓢(V,ℂ)] (eval : Y → F →L[ℂ] ℂ)
    (sep : ∀ f g, (∀ y, eval y f = eval y g) → f = g)
    (z : Y → V) (α : Y → ℂ)
    (hs : ∀ f : 𝓢(V,ℂ), ∃ h, ∀ y, eval y h = α y * f (z y)) :
    ∃ T : 𝓢(V,ℂ) →L[ℂ] F, ∀ f y, eval y (T f) = α y * f (z y) := by
  choose s he using hs
  let L : 𝓢(V,ℂ) →ₗ[ℂ] F := {
    toFun := s
    map_add' := fun f g ↦ sep _ _ (fun y ↦ by
      rw [map_add,he,he,he]
      change α y * (f (z y) + g (z y)) = _
      rw [mul_add])
    map_smul' := fun c f ↦ sep _ _ (fun y ↦ by
      rw [map_smul,he,he]
      change α y * (c * f (z y)) = c * _
      rw [mul_left_comm]) }
  have := frechet_baire 𝓢(V,ℂ)
  refine ⟨⟨L,QuotientDual.continuous_of_graph L ?_⟩,he⟩
  intro f g u hx hy
  apply sep
  intro y
  have hx' := ((continuous_const (y := α y)).mul (point (z y)).continuous).continuousAt
    (x := f) |>.tendsto.comp hx
  have hy' := ((eval y).continuous.tendsto _).comp hy
  change eval y (s f) = _
  rw [he]
  apply tendsto_nhds_unique hx'
  change Tendsto (fun n ↦ α y * u n (z y)) atTop (𝓝 (eval y g))
  simpa only [Function.comp_def,show ∀ f, L f = s f from fun _ ↦ rfl,he] using hy'

end BMSZ.Analysis.OpenCell.Kernel
