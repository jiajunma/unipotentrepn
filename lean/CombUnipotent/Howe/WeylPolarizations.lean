import CombUnipotent.Howe.WeylScale
import CombUnipotent.Howe.PolynomialBracket
import CombUnipotent.Howe.QuantizationChange

/-!
# Comparison of the Weyl operators across polarizations

Descale the letters after comparison. Consequently the map carries
the entire contraction, including its constant term, to the one
computed in the new representation.
-/

noncomputable section
namespace BMSZ.Howe
open Module Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
open scoped Classical

variable {E X : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
  {H : ClassicalSpace E} {ρ : E →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR H ρ)

def letterIn (h : Quantization.CCR H ρ) (x : E) : (weyl h).algebra :=
  ⟨ρ x,(weyl h).subalgebra (weyl_letter h x)⟩

theorem letterIn_eq (x : E) : letterIn h x =
    fockScale⁻¹ • (weyl h).element x := by
  apply Subtype.ext
  exact (inv_smul_smul₀ fockScale_ne (ρ x)).symm

variable [FiniteDimensional ℂ E]

def operatorIn (h : Quantization.CCR H ρ) (T : End ℂ E) : (weyl h).algebra :=
  ⟨Quantization.quantize H ρ T,weyl_operator h T⟩

theorem operatorIn_eq (T : End ℂ E) : operatorIn h T =
    (4*I)⁻¹ • ∑ i, letterIn h (T (Quantization.base E i)) * letterIn h (Quantization.mate H i) := by
  have inj : Function.Injective (weyl h).algebra.val := Subtype.val_injective
  apply inj
  rw [map_smul,map_sum]
  rfl

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] [Nontrivial X] [Nontrivial Y]
  {σ : E →ₗ[ℂ] End ℂ Y} (k : Quantization.CCR H σ)

def compareWeyl (h : Quantization.CCR H ρ) (k : Quantization.CCR H σ) :
    (weyl h).algebra ≃ₐ[ℂ] (weyl k).algebra :=
  (weyl h).comparison (weyl k) H.nondegenerate

theorem compare_letter (x : E) : compareWeyl h k (letterIn h x) = letterIn k x := by
  rw [letterIn_eq,letterIn_eq,map_smul,compareWeyl,CCR.comparison_element]

theorem compare_operator (T : End ℂ E) :
    compareWeyl h k (operatorIn h T) = operatorIn k T := by
  rw [operatorIn_eq,operatorIn_eq,map_smul,map_sum]
  simp only [map_mul,compare_letter]

end BMSZ.Howe
