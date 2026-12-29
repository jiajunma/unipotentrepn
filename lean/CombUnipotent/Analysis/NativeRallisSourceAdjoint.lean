import CombUnipotent.Analysis.NativeRallisSourceCasimir

/-! # The Casimir operator on a contragredient pair -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Generation
open _root_.BMSZ.Analysis.Positive

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : A.G →* (E →L[ℂ] E)} (w : WeakAction (S := A) π)
  {H : Type} [AddCommGroup H] [Module ℂ H]
  [UniformSpace H] [IsUniformAddGroup H] [PolynormableSpace ℂ H] [SeparatingDual ℂ H]
  {σ : A.G →* (H →L[ℂ] H)} (z : WeakAction (S := A) σ)
  {B : Pairing E H}

theorem motion_neg (X : tangentSpace A) (t : ℝ) :
    motion d X (-t) = (motion d X t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by
    rw [← (direction d X).add,neg_add_cancel,(direction d X).zero])

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] [PolynormableSpace ℂ H] [SeparatingDual ℂ H] in
theorem infinitesimal_adjoint (a : QuotientDual.Paired (⇑π) (⇑σ) B) (X : real A.space)
    (x : E) (y : H) :
    B x (infinitesimal d z X y) = - B (infinitesimal d w X x) y := by
  let L : E →L[ℂ] ℂ := ⟨B.flip y,a.continuous.comp (continuous_id.prodMk continuous_const)⟩
  let M : H →L[ℂ] ℂ := ⟨B x,a.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let Y := toTangent A X
  have ht := (WeakAction.operator_test d w Y x L).scomp_of_eq 0
    (hasDerivAt_id' (0:ℝ)).neg (by simp)
  simp only [Function.comp_def,Pi.neg_apply,motion_neg,neg_smul,one_smul] at ht
  have he : (fun t ↦ M (σ (motion d Y t) y)) = fun t ↦ L (π (motion d Y t)⁻¹ x) :=
    funext fun t ↦ a.adjoint _ x y
  have hm := WeakAction.operator_test d z Y y M
  rw [he] at hm
  exact hm.unique ht

theorem casimir_adjoint (u : CartanAxes A.space A.sig)
    (a : QuotientDual.Paired (⇑π) (⇑σ) B) (x : E) (y : H) :
    B x (casimir d u z y) = B (casimir d u w x) y := by
  rw [casimir_apply,casimir_apply]
  simp only [map_sub,map_sum,LinearMap.sub_apply,LinearMap.sum_apply,
    infinitesimal_adjoint d w z a,neg_neg]

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
