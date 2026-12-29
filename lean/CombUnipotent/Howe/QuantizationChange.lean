import CombUnipotent.Analysis.IntegralFockQuantization

/-!
# Naturality of quadratic quantization for a change of symplectic space

The bases on the two spaces are independently chosen. Expand the
transported first axis in the new basis, then contract the second
axis with the inverse image of its mate.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Quantization
open Module Finset
open scoped Classical

variable {E F M : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F] [AddCommGroup M] [Module ℂ M]
  {C : ClassicalSpace E} {D : ClassicalSpace F} (i : E ≃ₗ[ℂ] F)
  (hi : ∀ x y, D.B (i x) (i y) = C.B x y)

include hi

theorem transport_axes (P : F →ₗ[ℂ] F →ₗ[ℂ] M) :
    ∑ j, P (i (base E j)) (i (mate C j)) = ∑ k, P (base F k) (mate D k) := by
  have hm (k) : ∑ j, (base F).repr (i (base E j)) k • i (mate C j) = mate D k := by
    have he (j) : (base F).repr (i (base E j)) k = C.B (i.symm (mate D k)) (base E j) := by
      rw [← extract D,← hi,LinearEquiv.apply_symm_apply]
    simp only [he,← i.map_smul]
    rw [← map_sum,expand,i.apply_symm_apply]
  conv_lhs =>
    arg 2
    ext j
    rw [← (base F).sum_repr (i (base E j))]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← hm k,map_sum]
  simp only [map_smul]

theorem transport_quantize (ρ : E →ₗ[ℂ] Module.End ℂ M) (τ : F →ₗ[ℂ] Module.End ℂ M)
    (hρ : ∀ u, τ (i u) = ρ u) (A : Module.End ℂ E) (B : Module.End ℂ F)
    (h : ∀ x, B (i x) = i (A x)) :
    quantize D τ B = quantize C ρ A := by
  rw [quantize,quantize,← transport_axes i hi (block τ B)]
  simp only [block_apply,h,hρ]

end BMSZ.Analysis.SectionTen.Moment.Fock.Quantization
