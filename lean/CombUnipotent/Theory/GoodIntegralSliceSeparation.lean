import CombUnipotent.Theory.GoodIntegralSliceFactorization

/-! # Uniqueness of nearby representatives of a left coset -/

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
  (p : Factorization B S F E)

namespace Factorization

include p in
omit [IsTopologicalGroup G] in
theorem small {U : Set F} (hU : U ∈ 𝓝 0) :
    ∀ᶠ g in 𝓝 (1:G), g ∈ S → ∃ x ∈ U, (p.q x).val = g := by
  have hs : ∀ᶠ s : S in 𝓝 1, ∃ x ∈ U, (p.q x).val = s.val := by
    filter_upwards [p.subgroup U hU] with s h
    obtain ⟨x,hx,rfl⟩ := h
    exact ⟨x,hx,rfl⟩
  have hc : ∀ᶠ g in 𝓝[(S : Set G)] (1:G), ∃ x ∈ U, (p.q x).val = g :=
    (eventually_nhds_subtype_iff (S : Set G) (1 : S)
      (fun g ↦ ∃ x ∈ U, (p.q x).val = g)).mp hs
  exact eventually_nhdsWithin_iff.mp hc

/-- Nearby transverse representatives in the same left coset coincide. -/
theorem separate :
    ∀ᶠ z : E × E in 𝓝 0, p.u z.1 * (p.u z.2)⁻¹ ∈ S → z.1 = z.2 := by
  obtain ⟨U,hU,W,hW,h⟩ := mem_nhds_prod_iff.mp p.inverse
  have ht : Tendsto (fun z : E × E ↦ p.u z.1 * (p.u z.2)⁻¹) (𝓝 0) (𝓝 1) :=
    ((p.u_continuous.comp continuous_fst).mul
      (p.u_continuous.comp continuous_snd).inv).tendsto' _ _ (by simp [p.u_zero])
  have h₁ : Tendsto (Prod.fst : E × E → E) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have h₂ : Tendsto (Prod.snd : E × E → E) (𝓝 0) (𝓝 0) := continuous_snd.tendsto _
  filter_upwards [ht.eventually (p.small hU),h₁ hW,h₂ hW] with z he hx hy
  intro hs
  obtain ⟨x,hx',he'⟩ := he hs
  have a : p.v (B ((p.q 0).val * p.u z.1)) = (0,z.1) :=
    h (show (0,z.1) ∈ U ×ˢ W from ⟨mem_of_mem_nhds hU,hx⟩)
  have b : p.v (B ((p.q x).val * p.u z.2)) = (x,z.2) :=
    h (show (x,z.2) ∈ U ×ˢ W from ⟨hx',hy⟩)
  rw [p.q_zero,Subgroup.coe_one,one_mul] at a
  rw [he',inv_mul_cancel_right,a] at b
  exact congrArg Prod.snd b

end Factorization

end Slice

end BMSZ.Theory.GoodIntegral.Directional
