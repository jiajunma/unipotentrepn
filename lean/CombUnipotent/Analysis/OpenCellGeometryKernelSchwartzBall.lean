import CombUnipotent.Analysis.OpenCellGeometryKernelBundleAverage

/-! # Small balls along a proper matrix representation -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {S T : Type*} [Group S] [NormedAddCommGroup T]
  {F : S → T}

/-- A shrinking neighborhood in ambient coordinates, sliced at x. -/
def near (F : S → T) (x : T) : Set S :=
  {s | dist (F s) x ≤ (wt x)⁻¹}

omit [Group S] in
theorem wt_near {x : T} {s : S} (h : s ∈ near F x) : ‖F s‖ ≤ wt x := by
  have he : dist (F s) x ≤ 1 :=
    h.trans (inv_le_one_of_one_le₀ (wt_one x))
  unfold wt
  simpa only [dist_zero_right,add_comm] using
    (dist_triangle (F s) x 0).trans (add_le_add_left he _)

/-- Growth bound satisfied by the pair of a matrix and its inverse. -/
def Relative (F : S → T) : Prop :=
  ∀ s t, ‖F (s⁻¹*t)‖ ≤ 1 + (‖F s‖ + ‖F t‖) * dist (F s) (F t)

theorem relative_near (h : Relative F) {x : T} {s t : S}
    (hs : s ∈ near F x) (ht : t ∈ near F x) : ‖F (s⁻¹*t)‖ ≤ 5 := by
  have hd : dist (F s) (F t) ≤ (wt x)⁻¹ + (wt x)⁻¹ :=
    (dist_triangle_right _ _ x).trans (add_le_add hs ht)
  have he := mul_le_mul (add_le_add (wt_near hs) (wt_near ht)) hd
    dist_nonneg (by have := wt_pos x; positivity)
  refine (h s t).trans ((add_le_add le_rfl he).trans ?_)
  have hp := wt_pos x
  field_simp
  linarith

omit [Group S] in
theorem small {s : S} {x : T}
    (hx : x ∈ closedBall (F s) (2 * wt (F s))⁻¹) :
    s ∈ near F x ∧ wt x ≤ 2 * wt (F s) := by
  have hd := mem_closedBall.mp hx
  have h := wt_one (F s)
  have he : dist x (F s) ≤ 1 :=
    hd.trans (inv_le_one_of_one_le₀ (by linarith))
  have hb : wt x ≤ 2 * wt (F s) := by
    unfold wt
    have h₀ := dist_triangle x (F s) 0
    simp only [dist_zero_right] at h₀
    linarith [norm_nonneg (F s)]
  exact ⟨by rw [near,Set.mem_ofPred,dist_comm]; exact hd.trans (inv_anti₀ (wt_pos _) hb) ,hb⟩

variable [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableMul S] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  (μ : Measure S)
  [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]

theorem measure_near (hp : IsProperMap F) (h : Relative F) :
    ∃ C : ℝ, ∀ x, μ (near F x) ≠ ⊤ ∧ μ.real (near F x) ≤ C := by
  let K := F ⁻¹' closedBall 0 5
  have hk : μ K ≠ ⊤ := (hp.isCompact_preimage (isCompact_closedBall ..)).measure_ne_top
  refine ⟨μ.real K,fun x ↦ ?_⟩
  have hb : μ (near F x) ≤ μ K := by
    rcases (near F x).eq_empty_or_nonempty with he | ⟨s,hs⟩
    · simp [he]
    rw [← measure_preimage_mul μ s⁻¹ K]
    apply measure_mono
    intro t ht
    change F (s⁻¹*t) ∈ closedBall 0 5
    rw [mem_closedBall,dist_zero_right]
    exact relative_near h hs ht
  exact ⟨ne_top_of_le_ne_top hk hb,ENNReal.toReal_mono hk hb⟩

end Packing
end BMSZ.Analysis.OpenCell.Induction
