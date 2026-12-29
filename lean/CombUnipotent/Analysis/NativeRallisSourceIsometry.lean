import CombUnipotent.Analysis.NativeRallisSourceDualForm

/-! # Invariant inner products and transposed pairings -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Generation
open _root_.BMSZ.Analysis.Positive OpenCell.Closure
open scoped InnerProductSpace

variable {A : ClassicalGroup} {d : A.CoverData}
  {E H Q : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (H →L[ℂ] H)}
  {B : Pairing E H} {j : E →L[ℂ] Q} {v : H →L⋆[ℂ] Q}
  (hp : ∀ x y, B x y = ⟪v y,j x⟫_ℂ) (hd : DenseRange j)

theorem flip_pair (a : QuotientDual.Paired (⇑π) (⇑σ) B) :
    QuotientDual.Paired (⇑σ) (⇑π) B.flip := by
  refine ⟨a.continuous.comp (continuous_snd.prodMk continuous_fst),a.right,a.left,?_⟩
  intro g y x
  change B (π g x) y = B x (σ g⁻¹ y)
  rw [a.adjoint,inv_inv]

omit [IsUniformAddGroup E] in
theorem inner_preserved (j : E →L[ℂ] Q) (g : E →L[ℂ] E)
    (hg : ∀ x, ‖j (g x)‖ = ‖j x‖) (x y : E) :
    ⟪j (g x),j (g y)⟫_ℂ = ⟪j x,j y⟫_ℂ := by
  let J := pull (innerₛₗ ℂ) j.toLinearMap
  let F := pull J g.toLinearMap
  have he (x) : F x x = J x x := by
    change ⟪j (g x),j (g x)⟫_ℂ = ⟪j x,j x⟫_ℂ
    rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,hg]
  change F x y = J x y
  rw [polarization F,polarization J,he,he,he,he]

include hp hd in
omit [IsUniformAddGroup H] in
theorem metric_pair (h : ExactCost π (normA j)) :
    MetricPair A.native.K.subtype (⇑π) B.flip j v := by
  refine ⟨hd,fun y x ↦ hp x y,fun k x y ↦ ?_⟩
  have he := inner_preserved j (π (A.native.K.subtype k)) (h.isometry k) x
    (π (A.native.K.subtype k)⁻¹ y)
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at he
  exact he

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
