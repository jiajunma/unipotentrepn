import CombUnipotent.Analysis.OpenCellClosureHilbert
import CombUnipotent.Analysis.NativeRallisSourceAdjoint

/-! # Transferring operator estimates to a dual norm -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Generation
open _root_.BMSZ.Analysis.Positive OpenCell.Closure QuotientDual
open scoped InnerProductSpace

variable {A : ClassicalGroup} {d : A.CoverData}
  {E H Q : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)}
  {B : Pairing E H} {j : E →L[ℂ] Q} {v : H →L⋆[ℂ] Q}
  (hp : ∀ x y, B x y = ⟪v y,j x⟫_ℂ) (hd : DenseRange j)

include hd in
omit [IsUniformAddGroup E] in
theorem test_dense {q : Q} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ‖⟪q,j x⟫_ℂ‖ ≤ r * ‖j x‖) : ‖q‖ ≤ r := by
  have hh (t : Q) : ‖⟪q,t⟫_ℂ‖ ≤ r * ‖t‖ := by
    refine hd.induction_on t ?_ h
    exact isClosed_le (continuous_const.inner continuous_id |>.norm)
      (continuous_const.mul continuous_id.norm)
  have hc := hh q
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm] at hc
  nlinarith [norm_nonneg q]

include hp hd in
omit [IsUniformAddGroup E] [IsUniformAddGroup H] in
theorem transfer_bound {T : E →ₗ[ℂ] E} {U : H →ₗ[ℂ] H} {r : ℝ}
    (hr : 0 ≤ r) (ha : ∀ x y, B x (U y) = B (T x) y)
    (hb : ∀ x, normA j (T x) ≤ r * normA j x) (y : H) :
    normD v (U y) ≤ r * normD v y := by
  apply test_dense hd (mul_nonneg hr (norm_nonneg (v y)))
  intro x
  rw [← hp,ha,hp]
  apply (norm_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg (v y))).trans
  change ‖v y‖ * (r * ‖j x‖) ≤ r * ‖v y‖ * ‖j x‖
  exact le_of_eq (by ring)

include hp hd in
theorem transfer_shift (a : QuotientDual.Paired (⇑π) (⇑σ) B) {g : A.G} {r : ℝ} (hr : 0 ≤ r)
    (hb : ∀ x, normA j (π g⁻¹ x) ≤ r * normA j x) (y : H) :
    normD v (σ g y) ≤ r * normD v y :=
  transfer_bound hp hd (T := (π g⁻¹).toLinearMap) (U := (σ g).toLinearMap) hr
    (a.adjoint g) hb y

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
