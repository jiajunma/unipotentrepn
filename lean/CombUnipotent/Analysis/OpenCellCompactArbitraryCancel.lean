import CombUnipotent.Analysis.OpenCellCompactConjugateOperators

/-! # A common transverse complement for equivalent idempotents -/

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


open Module.End
variable (F G : D →ₗ[ℝ] D)

theorem choose_scalar :
    ∃ t : ℝ, (∀ x, F x = t • x → x = 0) ∧ Function.Injective ((LinearMap.id : D →ₗ[ℝ] D) - t • G) := by
  have hf : ({0} ∪ ({t | HasEigenvalue F t} ∪ (Inv.inv ⁻¹' {t | HasEigenvalue G t}))).Finite :=
    (Set.finite_singleton _).union ((finite_hasEigenvalue F).union
      (Set.Finite.preimage inv_injective.injOn (finite_hasEigenvalue G)))
  obtain ⟨t,ht⟩ := hf.exists_notMem
  have h₀ : t ≠ 0 := fun h ↦ ht (Or.inl h)
  refine ⟨t,fun x h ↦ Classical.byContradiction fun hx ↦ ht <| Or.inr <| Or.inl
    (hasEigenvalue_of_hasEigenvector (x := x) ⟨mem_eigenspace_iff.mpr h,hx⟩),?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change x-t • G x = 0 at hx
  have he : G x = t⁻¹ • x := ((inv_smul_eq_iff₀ h₀).mpr (sub_eq_zero.mp hx)).symm
  by_contra hn
  exact ht <| Or.inr <| Or.inr <| hasEigenvalue_of_hasEigenvector
    (f := G) (x := x) (μ := t⁻¹) ⟨mem_eigenspace_iff.mpr he,hn⟩

def completion (r : D ≃ₗ[ℝ] D) : D →ₗ[ℝ] D :=
  F + (LinearMap.id - F.comp G).comp
    (r.symm.toLinearMap.comp (LinearMap.id - G.comp F))

variable {F G} (r : D ≃ₗ[ℝ] D)
omit [FiniteDimensional ℝ D] in
theorem completion_apply (x : D) :
    completion F G r x =
      F x + (r.symm (x-G (F x)) - F (G (r.symm (x-G (F x))))) := rfl

omit [FiniteDimensional ℝ D] in
theorem completion_injective (hF : ∀ x, F (G (F x)) = F x)
    (hG : ∀ x, G (F (G x)) = G x)
    {t : ℝ} (ht : ∀ x, F x = t • x → x = 0) (hr : ∀ u, r u = u - t • G u) :
    Function.Injective (completion F G r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [completion_apply] at hx
  have hc := congrArg G hx
  rw [map_add,map_sub,hG,sub_self,add_zero,map_zero] at hc
  have he : F x = 0 := by rw [← hF,hc,map_zero]
  rw [hc,sub_zero,he,zero_add] at hx
  let w := r.symm x
  have hw : w = F (G w) := sub_eq_zero.mp hx
  have hu : x = w - t • G w := (r.apply_symm_apply x).symm.trans (hr w)
  rw [hu,map_sub,map_smul,← hw] at he
  have hz := ht w (sub_eq_zero.mp he)
  rw [hu,hz,map_zero,smul_zero,sub_zero]

end CompactFlags

end Compact
end BMSZ.Analysis.OpenCell
