import CombUnipotent.Howe.WeylOverlap
import CombUnipotent.Analysis.IntegralFockDualPair

/-!
# The normalization of the Fock generators

The Schrödinger and polynomial operators have central commutator
twice i times the symplectic form. Multiplying by (1-i)/2 gives
the generators of the filtered algebra. This leaves all quadratic
operators in the original convention.
-/

noncomputable section
namespace BMSZ.Howe
open Module Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
open scoped Classical

variable {E X : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
  {H : ClassicalSpace E} {ρ : E →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR H ρ)

def fockScale : ℂ := (1-I)/2

theorem fockScale_sq : fockScale * fockScale * (2*I) = 1 := by
  unfold fockScale
  linear_combination ((I-2)/2) * Complex.I_mul_I

theorem fockScale_ne : fockScale ≠ 0 := by
  intro h
  have := fockScale_sq
  rw [h,zero_mul,zero_mul] at this
  exact zero_ne_one this

def weyl (h : Quantization.CCR H ρ) : CCR H.B (End ℂ X) where
  gen := fockScale • ρ
  relation x y := by
    simp only [LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm]
    rw [← smul_sub,← smul_sub,h,smul_smul,smul_smul,← mul_assoc,
      fockScale_sq,one_mul]

include h

theorem weyl_gen (x : E) : (weyl h).gen x = fockScale • ρ x := rfl

theorem weyl_letter (x : E) : ρ x ∈ (weyl h).piece 1 := by
  have hx := ((weyl h).piece 1).smul_mem (fockScale⁻¹) ((weyl h).letter x)
  rwa [weyl_gen,inv_smul_smul₀ fockScale_ne] at hx

variable [FiniteDimensional ℂ E]

theorem weyl_operator (T : End ℂ E) : Quantization.quantize H ρ T ∈ (weyl h).algebra := by
  apply (weyl h).subalgebra (n := 1+1)
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ ↦
    (weyl h).product (weyl_letter h _) (weyl_letter h _))

theorem weyl_moves (hs : H.ε = -1) {T : End ℂ E} (ht : T ∈ H.g) :
    (weyl h).moves (Quantization.quantize H ρ T) T := by
  intro x
  rw [weyl_gen,weyl_gen,mul_smul_comm,smul_mul_assoc,← smul_sub,h.covariance hs ht]

end BMSZ.Howe
