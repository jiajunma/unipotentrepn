import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzBlock

/-! # Uniform height comparisons over compact families of test points -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {G H S U D : Type*} [Group G] [Group H] [Group S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)} {ι : G →* H} {η : S →* H}

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [TopologicalSpace H]

theorem size_continuous (hp : IsProperMap (graph B)) : Continuous (size B) :=
  continuous_const.add hp.continuous.norm

omit [TopologicalSpace H] in
theorem size_translate (t y : H) : size B t ≤ size B y * size B (t⁻¹ * y) := by
  rw [← size_inv B (t⁻¹ * y),mul_inv_rev,inv_inv]
  simpa only [mul_inv_cancel_left] using size_mul B y (y⁻¹*t)

def argument (ι : G →* H) (η : S →* H) (y : X → H) (g : G) (x : X) (s : S) : H :=
  η s⁻¹ * (ι g⁻¹ * y x)

namespace Blocks
variable (P : Blocks A B ι η)

include P in
theorem compact_bound (hp : IsProperMap (graph B)) {y : X → H} (hy : Continuous y) :
    ∃ K L : ℝ, 0 ≤ K ∧ 0 ≤ L ∧ ∀ g x s,
      height A g ≤ K * size B (argument ι η y g x s) ∧
      size B (η s) ≤ L * size B (argument ι η y g x s)^2 := by
  obtain ⟨C,hC,hg⟩ := P.bounded
  obtain ⟨D,hD⟩ := (isCompact_range ((size_continuous hp).comp hy)).bddAbove
  let M := 1 + ‖P.p‖ * ‖P.j‖
  have hm : 0 ≤ M := by unfold M; positivity
  have hD₀ := abs_nonneg D
  refine ⟨M * |D|, C * (M * |D|) * |D|,by positivity,by positivity,fun g x s ↦ ?_⟩
  have h : size B (ι g * η s) ≤ |D| * size B (argument ι η y g x s) := by
    apply (size_translate (ι g * η s) (y x)).trans
    rw [mul_inv_rev,mul_assoc,argument,map_inv,map_inv]
    have hd : size B (y x) ≤ D := hD (Set.mem_range_self x)
    exact mul_le_mul_of_nonneg_right (hd.trans (le_abs_self _)) (size_pos B _).le
  have e : height A g ≤ M * |D| * size B (argument ι η y g x s) := by
    rw [mul_assoc]
    exact (P.left g s).trans (mul_le_mul_of_nonneg_left h hm)
  refine ⟨e,?_⟩
  have h₁ := size_mul B (ι g)⁻¹ (ι g * η s)
  rw [inv_mul_cancel_left,size_inv] at h₁
  have h₂ := (hg g).trans (mul_le_mul_of_nonneg_left e hC)
  refine h₁.trans ((mul_le_mul h₂ h (size_pos _ _).le
    ((size_pos _ _).le.trans h₂)).trans_eq ?_)
  ring

end Blocks
end Packing
end BMSZ.Analysis.OpenCell.Induction
