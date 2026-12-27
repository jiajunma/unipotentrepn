import CombUnipotent.Analysis.OpenCellGeometryKernelSchwartzMatrix

/-! # Block calculation for the intermediate parabolic -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open Kernel MeasureTheory Filter Topology Metric
open scoped Classical

namespace Packing
variable {G H S U D : Type*} [Group G] [Group H] [Group S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {A : G → U →L[ℝ] U} {B : H →* (D →L[ℝ] D)} {ι : G →* H} {η : S →* H}

/-- The Levi quotient on the middle summand is the identity on S. The
inverse on G is obtained by a fixed linear adjoint operation. -/
structure Blocks (A : G → U →L[ℝ] U) (B : H →* (D →L[ℝ] D)) (ι : G →* H) (η : S →* H) where
  j : U →L[ℝ] D
  p : D →L[ℝ] U
  retract : ∀ x, p (j x) = x
  J : (U →L[ℝ] U) →L[ℝ] (U →L[ℝ] U)
  adjoint : ∀ g, A g⁻¹ = J (A g)
  block : ∀ g, B (ι g) = j.comp ((A g).comp p) + (1 - j.comp p)
  middle : ∀ s x, p (B (η s) (j x)) = x

namespace Blocks
variable (P : Blocks A B ι η)

theorem compress (g s) : P.p.comp ((B (ι g * η s)).comp P.j) = A g := by
  rw [map_mul,P.block]
  ext x
  change P.p (P.j (A g (P.p (B (η s) (P.j x)))) +
    (B (η s) (P.j x) - P.j (P.p (B (η s) (P.j x))))) = A g x
  rw [map_add,map_sub,P.retract,P.retract,sub_self,add_zero,P.middle]

theorem left (g s) :
    height A g ≤ (1 + ‖P.p‖ * ‖P.j‖) * size B (ι g * η s) := by
  have h : ‖A g‖ ≤ ‖P.p‖ * (size B (ι g * η s) * ‖P.j‖) := by
    rw [← P.compress g s]
    refine P.p.opNorm_comp_le _ |>.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact ((B _).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_right (norm_le B _) (norm_nonneg _))
  unfold height
  linarith [size_one B (ι g * η s)]

theorem single (g) :
    ‖B (ι g)‖ ≤ ‖P.j‖ * ‖P.p‖ * ‖A g‖ + ‖(1 : D →L[ℝ] D) - P.j.comp P.p‖ := by
  rw [P.block]
  apply norm_add_le_of_le _ le_rfl
  refine (P.j.opNorm_comp_le _).trans ?_
  rw [mul_assoc,mul_comm ‖P.p‖]
  exact mul_le_mul_of_nonneg_left ((A g).opNorm_comp_le _) (norm_nonneg _)

include P in
theorem bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ g, size B (ι g) ≤ C * height A g := by
  let a := ‖P.j‖ * ‖P.p‖
  let b := ‖(1 : D →L[ℝ] D) - P.j.comp P.p‖
  let c := ‖P.J‖
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := norm_nonneg _
  have hc : 0 ≤ c := norm_nonneg P.J
  refine ⟨1 + b + a * (1+c),by positivity,fun g ↦ ?_⟩
  have hx := norm_nonneg (A g)
  have he : ‖B (ι g)⁻¹‖ ≤ a * (c * ‖A g‖) + b := by
    rw [← map_inv]
    apply (P.single g⁻¹).trans
    rw [P.adjoint]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (P.J.le_opNorm _) ha) _
  unfold size wt graph height
  rw [Prod.norm_mk,add_max]
  have h : ‖B (ι g)‖ ≤ a * ‖A g‖ + b := P.single g
  apply max_le
  · linarith [mul_nonneg ha hc,mul_nonneg (mul_nonneg ha hc) hx,mul_nonneg hb hx]
  · linarith [mul_nonneg ha hc,mul_nonneg ha hx,mul_nonneg hb hx]

end Blocks
end Packing
end BMSZ.Analysis.OpenCell.Induction
