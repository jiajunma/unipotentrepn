import CombUnipotent.Analysis.NativeRallisReductiveTranspose
import CombUnipotent.Analysis.NativeRallisReductiveAverage
import CombUnipotent.Analysis.NativeRallisSourceIsometry

/-! # Translation, Casimir and compact isometry on the paired realization -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open BMSZ.Analysis.Positive MeasureTheory StarExact
open Closure
open scoped Classical InnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : G →* (E →L[ℂ] E)}
  {H : Type} [AddCommGroup H] [Module ℂ H] [UniformSpace H] [IsUniformAddGroup H]
  {σ : G →* (H →L[ℂ] H)}
  {B : Pairing E H}
  {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {j : E →L[ℂ] Q} {v : H →L⋆[ℂ] Q}
  (hp : ∀ x y, B x y = ⟪v y,j x⟫_ℂ) (hr : DenseRange j)

omit [TopologicalSpace G] in
theorem flip_pair (a : QuotientDual.Paired (⇑π) (⇑σ) B) :
    QuotientDual.Paired (⇑σ) (⇑π) B.flip := by
  refine ⟨a.continuous.comp (continuous_snd.prodMk continuous_fst),a.right,a.left,?_⟩
  intro g y x
  change B (π g x) y = B x (σ g⁻¹ y)
  rw [a.adjoint,inv_inv]

include hp hr in
theorem dual_cost (a : QuotientDual.Paired (⇑π) (⇑σ) B) (h : ExactCost d π (normA j)) :
    ExactCost d σ (normD v) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m,fun g y ↦ ?_⟩
  have hb := hm g⁻¹
  rw [d.radius.inverse] at hb
  exact transfer_bound hp hr (T := (π g⁻¹).toLinearMap) (U := (σ g).toLinearMap)
    (pow_nonneg (d.radius.pos _).le _) (a.adjoint g) hb y

include hp hr in
theorem dual_casimir {D : Fin n → E →L[ℂ] E} {U : Fin n → H →L[ℂ] H}
    (hd : ∀ i, Generates π (M.chart.d i) (D i))
    (hu : ∀ i, Generates σ (M.chart.d i) (U i))
    (a : QuotientDual.Paired (⇑π) (⇑σ) B) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, normA j (casimir c D x) ≤ C * normA j x) :
    ∀ y, normD v (casimir c U y) ≤ C * normD v y :=
  transfer_bound hp hr (T := casimir c D) (U := casimir c U) hC
    (casimir_adjoint a hd hu) h

include hp hr in
omit [IsUniformAddGroup H] in
theorem metric_pair (h : ExactCost d π (normA j)) :
    MetricPair K.subtype (⇑π) B.flip j v := by
  refine ⟨hr,fun y x ↦ hp x y,fun k x y ↦ ?_⟩
  have he := inner_preserved j (π (K.subtype k)) (h.isometry k) x
    (π (K.subtype k)⁻¹ y)
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at he
  exact he

end BMSZ.Analysis.OpenCell.Reductive
