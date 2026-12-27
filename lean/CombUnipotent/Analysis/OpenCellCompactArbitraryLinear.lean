import CombUnipotent.Analysis.OpenCellCompactArbitraryCancel

/-! # Extending partial isometries compatibly with extra operators -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
namespace CompactFlags
variable {E D I : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]


variable {F G : D →ₗ[ℝ] D} (r : D ≃ₗ[ℝ] D)

omit [FiniteDimensional ℝ D] in
theorem completion_commute {t : ℝ} (hr : ∀ u, r u = u - t • G u)
    {b : D →ₗ[ℝ] D} (hF : ∀ x, F (b x) = b (F x)) (hG : ∀ x, G (b x) = b (G x))
    (x : D) : completion F G r (b x) = b (completion F G r x) := by
  have hc (y : D) : r.symm (b y) = b (r.symm y) := by
    apply r.injective
    rw [r.apply_symm_apply,hr,hG,← map_smul,← map_sub,← hr,r.apply_symm_apply]
  rw [completion_apply,completion_apply,hF,hG,← map_sub,hc,hG,hF,map_add,map_sub b]

omit [FiniteDimensional ℝ D] in
theorem completion_fixed (x : D) (h : G (F x) = x) : completion F G r x = F x := by
  rw [completion_apply,h,sub_self,map_zero,map_zero,map_zero,sub_zero,add_zero]

omit [FiniteDimensional ℝ D] in
theorem completion_inner (he : ∀ x y, ⟪F x,y⟫_ℝ = ⟪x,G y⟫_ℝ)
    (hg : ∀ x, G (F (G x)) = G x)
    (x : D) (h : G (F x) = x) (y : D) :
    ⟪completion F G r x,completion F G r y⟫_ℝ = ⟪x,y⟫_ℝ := by
  rw [completion_fixed r x h,he,completion_apply,map_add,map_sub,hg,sub_self,add_zero,
    ← he,real_inner_comm,he,h,real_inner_comm]

theorem extension (F G : D →ₗ[ℝ] D) (hF : ∀ x, F (G (F x)) = F x)
    (hG : ∀ x, G (F (G x)) = G x) (he : ∀ x y, ⟪F x,y⟫_ℝ = ⟪x,G y⟫_ℝ) :
    ∃ L : D →ₗ[ℝ] D, Function.Injective L ∧ (∀ x, G (F x) = x → L x = F x) ∧
      (∀ x, G (F x) = x → ∀ y, ⟪L x,L y⟫_ℝ = ⟪x,y⟫_ℝ) ∧
      ∀ b : D →ₗ[ℝ] D, (∀ x, F (b x) = b (F x)) → (∀ x, G (b x) = b (G x)) →
        ∀ x, L (b x) = b (L x) := by
  obtain ⟨t,ht,hi⟩ := choose_scalar F G
  let R := LinearEquiv.ofBijective (LinearMap.id - t • G)
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨_,completion_injective R hF hG ht (t := t) (fun _ ↦ rfl),
    completion_fixed R,completion_inner R he hG,
    fun b h k ↦ completion_commute R (t := t) (fun _ ↦ rfl) h k⟩

end CompactFlags

end Compact
end BMSZ.Analysis.OpenCell
