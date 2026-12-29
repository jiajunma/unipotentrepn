import CombUnipotent.Analysis.NativeDenseExtension
import Mathlib.Analysis.InnerProductSpace.Dual
import CombUnipotent.Analysis.NativeRallisSourcePlacement

/-! # Riesz representatives of the contragredient pairing -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open _root_.BMSZ.Analysis.Positive OpenCell.Closure
open scoped InnerProductSpace ComplexConjugate NNReal

variable {E H Q : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {j : E →L[ℂ] Q} {B : Pairing E H} {p : Seminorm ℂ H}

theorem riesz_pair (hj : Function.Injective j) (hd : DenseRange j) (hc : Continuous p)
    (hb : ∀ x y, ‖B x y‖ ≤ ‖j x‖ * p y) :
    ∃ v : H →L⋆[ℂ] Q, ∀ x y, B x y = ⟪v y,j x⟫_ℂ := by
  have ex (y : H) : ∃ L : Q →L[ℂ] ℂ, (∀ x, L (j x) = B x y) ∧
      ∀ z, ‖L z‖ ≤ p y * ‖z‖ := by
    let c : NNReal := ⟨p y,apply_nonneg _ _⟩
    exact Matching.extend_dense j.toLinearMap hj hd (B.flip y) (p := c • normSeminorm ℂ Q)
      (continuous_const.mul continuous_norm) fun x ↦ (hb x y).trans_eq (mul_comm _ _)
  choose L he hl using ex
  let r (y : H) := (InnerProductSpace.toDual ℂ Q).symm (L y)
  have e (y : H) (z : Q) : ⟪r y,z⟫_ℂ = L y z := InnerProductSpace.toDual_symm_apply
  have hu (y : H) : ‖r y‖ ≤ p y :=
    test_dense hd (apply_nonneg _ _) fun x ↦ by rw [e]; exact hl _ _
  have ext (u v : Q) (h : ∀ x, ⟪u,j x⟫_ℂ = ⟪v,j x⟫_ℂ) : u = v := by
    apply ext_inner_right ℂ
    intro z
    refine hd.induction_on z ?_ h
    exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  let V : H →ₗ⋆[ℂ] Q := {
    toFun := r
    map_add' := fun a b ↦ ext _ _ fun x ↦ by
      rw [inner_add_left,e,e,e,he,he,he,map_add]
    map_smul' := fun c a ↦ ext _ _ fun x ↦ by
      rw [inner_smul_left,e,e,he,he,map_smul,smul_eq_mul,starRingEnd_self_apply] }
  have hv : Continuous V := by
    apply continuous_of_continuousAt_zero
    rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hu (by simpa only [map_zero] using hc.tendsto 0)
  exact ⟨⟨V,hv⟩,fun x y ↦ ((e y (j x)).trans (he y x)).symm⟩

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
