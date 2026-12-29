import CombUnipotent.Howe.WeylRanges

/-!
# Equivariance of the quadratic operators

The symmetry acts on the generated algebra. The proof uses
contraction with the inverse form in both coordinates. No action
on the entire endomorphism algebra is required.
-/

noncomputable section
namespace BMSZ.Howe
open Module Analysis.SectionTen.Moment Fock ClassicalSpace
open Complex (I)
open scoped Classical

variable {E X : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
  {H : ClassicalSpace E} {ρ : E →ₗ[ℂ] End ℂ X}
  (h : Quantization.CCR H ρ)

variable [FiniteDimensional ℂ E]
  {F Y : Type} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup Y] [Module ℂ Y] {K : ClassicalSpace F}
  {σ : F →ₗ[ℂ] End ℂ Y} (k : Quantization.CCR K σ)
  (f : (weyl h).algebra →ₐ[ℂ] (weyl k).algebra)
  (i : E ≃ₗ[ℂ] F) (hi : ∀ x y, K.B (i x) (i y) = H.B x y)
  (e : ∀ x, f ((weyl h).element x) = (weyl k).element (i x))

include e in
omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem map_letterIn (x : E) : f (letterIn h x) = letterIn k (i x) := by
  rw [letterIn_eq,letterIn_eq,map_smul,e]

include e hi in
theorem map_operatorIn (T : End ℂ E) (R : End ℂ F) (d : ∀ x, R (i x) = i (T x)) :
    f (operatorIn h T) = operatorIn k R := by
  rw [operatorIn_eq,map_smul,map_sum]
  have inj : Function.Injective (weyl k).algebra.val := Subtype.val_injective
  apply inj
  rw [map_smul,map_sum]
  simp only [map_mul,map_letterIn h k f i e]
  change (4*I)⁻¹ • ∑ j, σ (i (T (Quantization.base E j))) * σ (i (Quantization.mate H j)) =
    Quantization.quantize K σ R
  rw [Quantization.quantize,← Quantization.transport_axes i hi]
  simp only [Quantization.block_apply,d]

end BMSZ.Howe
