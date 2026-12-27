import CombUnipotent.Analysis.IntegralFockContract

/-! # Infinitesimal and group covariance of the algebraic quadratic operators -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module Finset
open Complex (I)
open scoped Classical TensorProduct

variable {E M : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup M] [Module ℂ M] (C : ClassicalSpace E)

namespace Quantization

variable (ρ : E →ₗ[ℂ] Module.End ℂ M)

def block (T : Module.End ℂ E) : E →ₗ[ℂ] E →ₗ[ℂ] Module.End ℂ M :=
  ((LinearMap.mul ℂ (Module.End ℂ M)).comp (ρ.comp T)).compl₂ ρ

omit [FiniteDimensional ℂ E] in
theorem block_apply (T : Module.End ℂ E) (x y : E) :
    block ρ T x y = ρ (T x) * ρ y := rfl

def quantize (T : Module.End ℂ E) : Module.End ℂ M :=
  (4*I)⁻¹ • ∑ i, block ρ T (base E i) (mate C i)

variable {C ρ}

def CCR (C : ClassicalSpace E) (ρ : E →ₗ[ℂ] Module.End ℂ M) : Prop :=
  ∀ x y, ρ x * ρ y - ρ y * ρ x = (2*I*C.B x y) • (1 : Module.End ℂ M)

variable (h : CCR C ρ) {T S : Module.End ℂ E}

omit [FiniteDimensional ℂ E] in
theorem CCR.block_commutator (h : CCR C ρ) (x y z : E) :
    ρ x * ρ y * ρ z - ρ z * (ρ x * ρ y) =
      (2 * I) • (C.B y z • ρ x + C.B x z • ρ y) := by
  rw [show ρ x * ρ y * ρ z - ρ z * (ρ x * ρ y) =
    ρ x * (ρ y * ρ z - ρ z * ρ y) + (ρ x * ρ z - ρ z * ρ x) * ρ y by noncomm_ring,
    h,h,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,smul_add,smul_smul,smul_smul]

include h

theorem CCR.covariance (hs : C.ε = -1) (hT : T ∈ C.g) (z : E) :
    quantize C ρ T * ρ z - ρ z * quantize C ρ T = ρ (T z) := by
  have ha : ∑ i, C.B (mate C i) z • ρ (T (base E i)) = ρ (T z) := by
    simp only [extract,← map_smul,← map_sum,(base E).sum_repr]
  have hb : ∑ i, C.B (T (base E i)) z • ρ (mate C i) = ρ (T z) := by
    have he (i) : C.B (T (base E i)) z = C.B (T z) (base E i) := by
      rw [eq_neg_of_add_eq_zero_left (hT _ _),C.B_swap (T z) (base E i)]
      rw [hs,neg_one_mul,neg_neg]
    simp only [he,← map_smul,← map_sum,expand]
  rw [quantize,smul_mul_assoc,mul_smul_comm,← smul_sub,sum_mul,mul_sum,← sum_sub_distrib]
  simp only [block_apply,h.block_commutator,← Finset.smul_sum,sum_add_distrib,ha,hb]
  rw [← two_smul ℂ,smul_smul,smul_smul,mul_assoc,show (2 * I) * 2 = 4 * I by ring,
    inv_mul_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero),one_smul]

theorem CCR.commute (hs : C.ε = -1) (hT : T ∈ C.g) (hc : Commute T S) :
    Commute (quantize C ρ T) (quantize C ρ S) := by
  let D := quantize C ρ T
  have he (x y : E) :
      D * block ρ S x y - block ρ S x y * D =
        block ρ S (T x) y + block ρ S x (T y) := by
    rw [block_apply,block_apply,block_apply,show S (T x) = T (S x) from DFunLike.congr_fun hc.eq.symm x,
      ← h.covariance hs hT (S x),← h.covariance hs hT y]
    dsimp [D]
    noncomm_ring
  change D * _ = _ * D
  rw [← sub_eq_zero,quantize,mul_smul_comm,smul_mul_assoc,← smul_sub,mul_sum,sum_mul,
    ← sum_sub_distrib]
  simp only [he,sum_add_distrib,tangent C _ T hT,neg_add_cancel,smul_zero]

omit h

theorem conjugate (g : E ≃ₗ[ℂ] E) (hg : g ∈ C.isometryGroup)
    (A : Module.End ℂ M) (hA : ∀ x, A * ρ x = ρ (g x) * A)
    (hT : ∀ x, T (g x) = g (T x)) :
    Commute A (quantize C ρ T) := by
  have he (x y : E) : A * block ρ T x y = block ρ T (g x) (g y) * A := by
    rw [block_apply,block_apply,← mul_assoc,hA,mul_assoc,hA,← mul_assoc,hT]
  change A * _ = _ * A
  rw [quantize,mul_smul_comm,smul_mul_assoc,mul_sum]
  simp only [he,← sum_mul,axes C _ g hg]

end Quantization
end BMSZ.Analysis.SectionTen.Moment.Fock
