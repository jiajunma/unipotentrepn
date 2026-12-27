import CombUnipotent.Analysis.OpenCellGeometryKernelAtlas

/-! # A finite partition from arbitrary scalar bundle patches -/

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

namespace Atlas
variable (P : Atlas pr ev I V)

variable [IsUniformAddGroup F] [ContinuousSMul ℂ F] [FirstCountableTopology F]
  [CompleteSpace F] [CompleteSpace 𝓢(V,ℂ)]
  {s : Y → E} {T : Y → CompletedTensor E F →L[ℂ] E}
  (he : ∀ y x f, T y (pureTensor x f) = ev y f • x)

include he in
theorem finite (hs : P.Section s) (r : Y₀ → ℂ)
    (hr : ∀ i, ContDiff ℝ ∞ (fun x ↦ r (pr (P.lift i x)))) (J : Finset I) :
    ∃ w, ∀ y, T y w = (r (pr y) * (1 - ∏ i ∈ J, (1 - P.bump i (pr y)))) • s y := by
  classical
  induction J using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨u,hu⟩ := ih
    let b := fun y ↦ r y * ∏ j ∈ J, (1 - P.bump j y)
    have hb : ContDiff ℝ ∞ (fun x ↦ b (pr (P.lift i x))) :=
      (hr i).mul (contDiff_prod fun j _ ↦ contDiff_const.sub (P.bump_smooth j i))
    obtain ⟨v,hv⟩ := P.patch he hs i b hb
    refine ⟨u+v,fun y ↦ ?_⟩
    rw [map_add,hu,hv,← add_smul,Finset.prod_insert hi]
    congr 1
    unfold b
    ring

include he in
/-- A compactly supported scalar multiple of a weakly smooth vector section
is the image of a completed tensor. -/
theorem compact_lift (hs : P.Section s) (r : Y₀ → ℂ)
    (hr : ∀ i, ContDiff ℝ ∞ (fun x ↦ r (pr (P.lift i x))))
    (hk : HasCompactSupport r) : ∃ w, ∀ y, T y w = r (pr y) • s y := by
  let U := fun i ↦ interior {y | P.bump i y = 1}
  have hc : tsupport r ⊆ ⋃ i, U i := by
    intro y _
    obtain ⟨i,hi⟩ := P.cover y
    exact Set.mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr hi⟩
  obtain ⟨J,hJ⟩ := IsCompact.elim_finite_subcover hk U (fun _ ↦ isOpen_interior) hc
  obtain ⟨w,hw⟩ := P.finite he hs r hr J
  refine ⟨w,fun y ↦ ?_⟩
  rw [hw]
  by_cases h : r (pr y) = 0
  · simp [h]
  obtain ⟨i,hi,hU⟩ := Set.mem_iUnion₂.mp (hJ (subset_tsupport _ h))
  have hb : P.bump i (pr y) = 1 := interior_subset hU
  rw [Finset.prod_eq_zero hi (by rw [hb,sub_self]),sub_zero,mul_one]

end Atlas
end BMSZ.Analysis.OpenCell.Kernel
