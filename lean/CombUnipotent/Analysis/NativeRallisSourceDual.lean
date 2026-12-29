import CombUnipotent.Analysis.NativeRallisSourceSlope
import CombUnipotent.Analysis.NativeRallisSourceTransfer

/-! # Dual translation bounds and bounded signed trace operators -/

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

theorem ExactCost.controlled {p : Seminorm ℂ E} (h : ExactCost π p) (hc : Continuous p) :
    ∃ q : BMSZ.Howe.Scale.Controlled π, q.p = p := by
  obtain ⟨n,hb⟩ := h
  exact ⟨⟨p,hc,fun g ↦ (factor A g)^n,fun g ↦ pow_pos
    (one_pos.trans_le (factor_one g)) _,(factor_cont A).pow _,hb⟩,rfl⟩

include hp hd in
theorem dual_controlled (a : QuotientDual.Paired (⇑π) (⇑σ) B) (h : ExactCost π (normA j)) :
    ∃ q : BMSZ.Howe.Scale.Controlled σ, q.p = normD v := by
  obtain ⟨n,hb⟩ := h
  have hr (g : A.G) : 0 < (factor A g⁻¹)^n :=
    pow_pos (one_pos.trans_le (factor_one _)) _
  exact ⟨⟨normD v,v.continuous.norm,fun g ↦ (factor A g⁻¹)^n,hr,
    ((factor_cont A).comp continuous_inv).pow _,
    fun g ↦ transfer_shift hp hd a (hr g).le (hb _)⟩,rfl⟩

include hp hd in
theorem dual_growth (a : QuotientDual.Paired (⇑π) (⇑σ) B) (h : LocalGrowth d π (normA j)) :
    LocalGrowth d σ (normD v) := by
  intro X
  obtain ⟨C,hC,hb⟩ := h X
  have hn : Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun t : ℝ ↦ t) (𝓝 0) (𝓝 0)).neg
  refine ⟨C,hC,?_⟩
  filter_upwards [hn.eventually hb] with t ht
  simp only [motion_neg,abs_neg] at ht
  exact transfer_shift hp hd a (by positivity) ht

variable [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  [PolynormableSpace ℂ H] [SeparatingDual ℂ H]

include hp hd in
theorem dual_casimir (u : CartanAxes A.space A.sig)
    (w : WeakAction (S := A) π) (z : WeakAction (S := A) σ)
    (a : QuotientDual.Paired (⇑π) (⇑σ) B) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, normA j (casimir d u w x) ≤ C * normA j x) :
    ∀ y, normD v (casimir d u z y) ≤ C * normD v y :=
  transfer_bound hp hd (T := casimir d u w) (U := casimir d u z) hC
    (casimir_adjoint d w z u a) h

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
