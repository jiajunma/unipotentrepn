import CombUnipotent.Analysis.IntegralFockQuantization

/-!
# Brackets for the quadratic action on the polynomial oscillator

Keep the symmetrized quadratic operators, including their scalar part.
Contraction with the inverse form kills the two tangent terms exactly.
The compact covariance calculation works before taking any quotient.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock.Quantization
open Module Finset
open Complex (I)
open scoped Classical

variable {E M : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup M] [Module ℂ M] {C : ClassicalSpace E}
  {ρ : E →ₗ[ℂ] Module.End ℂ M} {T S : Module.End ℂ E}

def quadratic (C : ClassicalSpace E) (ρ : E →ₗ[ℂ] Module.End ℂ M) :
    Module.End ℂ E →ₗ[ℂ] Module.End ℂ M where
  toFun := quantize C ρ
  map_add' T S := by
    simp only [quantize,block_apply,LinearMap.add_apply,map_add,add_mul,sum_add_distrib,smul_add]
  map_smul' c T := by
    simp only [quantize,block_apply,LinearMap.smul_apply,map_smul,smul_mul_assoc,
      RingHom.id_apply,← Finset.smul_sum]
    exact smul_comm _ _ _

theorem CCR.bracket (h : CCR C ρ) (hs : C.ε = -1) (hT : T ∈ C.g) (S : Module.End ℂ E) :
    quantize C ρ (T * S - S * T) =
    quantize C ρ T * quantize C ρ S - quantize C ρ S * quantize C ρ T := by
  let D := quantize C ρ T
  have he (x y : E) :
      D * block ρ S x y - block ρ S x y * D =
        block ρ (T * S - S * T) x y + block ρ S (T x) y + block ρ S x (T y) := by
    simp only [block_apply,LinearMap.sub_apply,mul_apply_eq_comp,map_sub,sub_mul,
      sub_add_cancel]
    rw [← h.covariance hs hT (S x),← h.covariance hs hT y]
    dsimp [D]
    noncomm_ring
  change _ = D * _ - _ * D
  rw [quantize,quantize,mul_smul_comm,smul_mul_assoc,← smul_sub,mul_sum,sum_mul,
    ← sum_sub_distrib]
  simp only [he,sum_add_distrib,tangent C (block ρ S) T hT,add_assoc,neg_add_cancel,add_zero]

theorem covariant (g : E ≃ₗ[ℂ] E) (hg : g ∈ C.isometryGroup)
    (A : Module.End ℂ M) (hA : ∀ x, A * ρ x = ρ (g x) * A)
    (hT : ∀ x, S (g x) = g (T x)) :
    A * quantize C ρ T = quantize C ρ S * A := by
  have he (x y : E) : A * block ρ T x y = block ρ S (g x) (g y) * A := by
    rw [block_apply,block_apply,← mul_assoc,hA,mul_assoc,hA,← mul_assoc,hT]
  rw [quantize,quantize,mul_smul_comm,smul_mul_assoc,mul_sum]
  simp only [he,← sum_mul,axes C _ g hg]

end BMSZ.Analysis.SectionTen.Moment.Fock.Quantization
