import CombUnipotent.Theory.GoodIntegralSliceSeparation

/-! # The transverse inverse at nearby representatives -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {B : G →* (D →L[ℝ] D)}
  {S : Subgroup G} {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Factorization
variable (p : Factorization B S F E)

def transverse (a : D →L[ℝ] D) := (p.v a).2

omit [IsTopologicalGroup G] in
theorem germ (hb : Continuous B) :
    ∀ᶠ y in 𝓝 (0:E), p.transverse (B (p.u y)) = y ∧
      ContDiffAt ℝ ∞ p.transverse (B (p.u y)) ∧
      ∀ᶠ g in 𝓝 (p.u y), g * (p.u (p.transverse (B g)))⁻¹ ∈ S := by
  have ht : Tendsto p.u (𝓝 0) (𝓝 1) := p.u_continuous.tendsto' _ _ p.u_zero
  have hB : Tendsto B (𝓝 1) (𝓝 1) := by simpa using hb.tendsto 1
  have hr : Tendsto (fun y : E ↦ ((0:F),y)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto _
  filter_upwards [hr.eventually p.inverse,ht.eventually p.retraction.eventually_nhds,
    (hB.comp ht).eventually (p.v_smooth.eventually (by simp))] with y hy h hc
  rw [p.q_zero,Subgroup.coe_one,one_mul] at hy
  refine ⟨congrArg Prod.snd hy,(hc.of_le (by simp)).snd,?_⟩
  filter_upwards [h] with g hg
  have e : g * (p.u (p.transverse (B g)))⁻¹ = (p.q (p.v (B g)).1).val :=
    (eq_mul_inv_iff_mul_eq.mpr hg).symm
  rw [e]
  exact (p.q _).prop

end Factorization

end Slice

end BMSZ.Theory.GoodIntegral.Directional
