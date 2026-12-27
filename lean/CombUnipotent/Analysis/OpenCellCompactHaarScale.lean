import CombUnipotent.Analysis.OpenCellCompactHaarCube

/-! # Product boxes from scaled matrix directions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixBox
open scoped Pointwise
open ContinuousLinearMap
variable {K W E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : K →* (W →L[ℝ] W)} {n : ℕ}


omit [IsTopologicalGroup K] in
theorem scaled (d : ℝ → K) (hd : Direction d) (r : ℝ) : Direction (fun t ↦ d (r*t)) :=
  ⟨hd.cont.comp (continuous_const.mul continuous_id),by simp [hd.zero],
    by intro s t; rw [mul_add,hd.add]⟩

theorem product_box (d : Fin n → ℝ → K) (hd : ∀ i, Direction (d i)) (r : ℝ) :
    ∃ ps : List (Axis {d : ℝ → K | Direction d}), ∀ (k : K) (f : C(K,ℝ)),
      box ps f k = ∫ x in cube n, f (k * word d (r • x)) := by
  induction n with
  | zero =>
    refine ⟨[],fun k f ↦ ?_⟩
    simp only [word,mul_one,integral_empty]
    rfl
  | succ n ih =>
    let d' := fun i : Fin n ↦ d i.succ
    obtain ⟨ps,hps⟩ := ih d' (fun i ↦ hd i.succ)
    let p : Axis {d : ℝ → K | Direction d} :=
      ⟨fun t ↦ d 0 (r*t),scaled _ (hd 0) r,scaled _ (hd 0) r⟩
    refine ⟨p::ps,fun k f ↦ ?_⟩
    change (∫ t in (0:ℝ)..1, box ps f (k*p.val t)) = _
    rw [integral_cube (fun x ↦ f (k * word d (r • x))) (f.continuous.comp
      (continuous_const.mul ((cont d hd).comp (continuous_id.const_smul r))))]
    simp only [hps,word,Pi.smul_apply,Fin.cons_zero,Fin.cons_succ,mul_assoc]
    rfl

theorem shrink (s : Set (Fin n → ℝ)) (hs : s ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ r • cube n ⊆ s := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨r/2,half_pos hr,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply h
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (half_pos hr).le]
  have he : ‖x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    rw [Real.norm_of_nonneg (hx.1 i)]
    exact hx.2 i
  exact (mul_le_of_le_one_right (half_pos hr).le he).trans_lt (half_lt_self hr)

end MatrixBox

end Compact
end BMSZ.Analysis.OpenCell
