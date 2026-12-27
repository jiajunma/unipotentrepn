import CombUnipotent.Analysis.IntegralFockBracket

/-! # Basis-independent contraction for the oscillator differential -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open Module Finset
open Complex (I)
open scoped Classical TensorProduct

variable {E M : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [AddCommGroup M] [Module ℂ M] (C : ClassicalSpace E)

namespace Quantization

abbrev base (E : Type*) [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] :=
  finBasis ℂ E

def mate (i : Fin (finrank ℂ E)) : E :=
  (C.B.toDual C.nondegenerate).symm ((base E).coord i)

theorem extract (i) (x : E) : C.B (mate C i) x = (base E).repr x i :=
  LinearMap.BilinForm.apply_toDual_symm_apply (B := C.B) (hB := C.nondegenerate) _ _

theorem expand (x : E) : ∑ i, C.B x (base E i) • mate C i = x := by
  apply sub_eq_zero.mp
  apply C.nondegenerate.1
  intro y
  rw [map_sub,map_sum,LinearMap.sub_apply,LinearMap.sum_apply]
  conv_rhs => rw [← sub_self (C.B x y)]
  apply congrArg (· - C.B x y)
  conv_rhs => rw [← (base E).sum_repr y,map_sum]
  exact sum_congr rfl fun i _ ↦ by rw [map_smul,LinearMap.smul_apply,extract,map_smul,smul_eq_mul,
    smul_eq_mul,mul_comm]

theorem mate_change (T S : Module.End ℂ E) (h : ∀ x y, C.B (S x) y = C.B x (T y)) (j) :
    ∑ i, (base E).repr (T (base E i)) j • mate C i = S (mate C j) := by
  simp only [← extract C,← h,expand]

theorem contraction (P : E →ₗ[ℂ] E →ₗ[ℂ] M) (T S : Module.End ℂ E)
    (h : ∀ x y, C.B (S x) y = C.B x (T y)) :
    ∑ i, P (T (base E i)) (mate C i) = ∑ i, P (base E i) (S (mate C i)) := by
  conv_lhs =>
    arg 2
    ext i
    rw [← (base E).sum_repr (T (base E i))]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mate_change C T S h j,map_sum]
  simp only [map_smul]

theorem axes (P : E →ₗ[ℂ] E →ₗ[ℂ] M) (g : E ≃ₗ[ℂ] E) (hg : g ∈ C.isometryGroup) :
    ∑ i, P (g (base E i)) (g (mate C i)) = ∑ i, P (base E i) (mate C i) := by
  have h (x y) : C.B (g.symm x) y = C.B x (g y) := by
    rw [← hg (g.symm x),LinearEquiv.apply_symm_apply]
  have hh := contraction C (P.compl₂ g.toLinearMap) g.toLinearMap g.symm.toLinearMap h
  simpa only [LinearMap.compl₂_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply] using hh

theorem tangent (P : E →ₗ[ℂ] E →ₗ[ℂ] M) (T : Module.End ℂ E) (hT : T ∈ C.g) :
    ∑ i, P (T (base E i)) (mate C i) = - ∑ i, P (base E i) (T (mate C i)) := by
  have h (x y) : C.B ((-T) x) y = C.B x (T y) := by
    rw [LinearMap.neg_apply,map_neg,LinearMap.neg_apply,eq_neg_of_add_eq_zero_left (hT x y),neg_neg]
  rw [contraction C P T (-T) h]
  simp only [LinearMap.neg_apply,map_neg,sum_neg_distrib]

end Quantization
end BMSZ.Analysis.SectionTen.Moment.Fock
