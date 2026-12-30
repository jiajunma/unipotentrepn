import CombUnipotent.LeviExtension.RegularOmegaTranslate
import CombUnipotent.LeviExtension.RegularOmegaProductEval
import CombUnipotent.LeviExtension.RegularOmegaRestriction
import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularOmegaPoint

/-! # Evaluate the residual identity at χ -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G Ω : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    {M : Type} [AddCommGroup M] [Module ℂ M]
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [Module Ω Z] [IsScalarTower ℂ Ω Z]

/-- Evaluate the residual identity at χ. -/
theorem regular_omega_residual
    (χ : A →ₐ[ℂ] Ω)
    (T : G → End ℂ M)
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ Effective.regular A M)
    (R : G → End ℂ Y)
    (hR : ∀ y : Y, (fun g ↦ R g y) ∈ Effective.regular A Y)
    (q : (Ω ⊗[ℂ] M) →ₗ[Ω] Z)
    (l : (Ω ⊗[ℂ] Y) →ₗ[Ω] Ω)
    (x : Ω ⊗[ℂ] Y)
    (z : Ω ⊗[ℂ] M)
    (m : Ω ⊗[ℂ] M)
    (h : ∀ g, q ((T g).baseChange Ω z) = l ((R g).baseChange Ω x) • q ((T g).baseChange Ω m)) :
    q ((regularOperator (regularPointMap χ M) T) z) =
      l ((regularOperator (regularPointMap χ Y) R) x) •
        q ((regularOperator (regularPointMap χ M) T) m) := by
  have hr : (fun g ↦ l ((R g).baseChange Ω x)) ∈ Effective.regular A Ω :=
    regular_omega_restriction R hR x l
  have hf : (fun g ↦ q ((T g).baseChange Ω m)) ∈ Effective.regular A Z :=
    regular_omega_restriction T hT m q
  have hF :
      (fun g ↦ q ((T g).baseChange Ω z)) =
        (fun g ↦ l ((R g).baseChange Ω x) • q ((T g).baseChange Ω m)) := by
    funext g
    exact h g
  have hprod :
      regularOmegaPoint χ Z (fun g ↦ q ((T g).baseChange Ω z)) =
        regularOmegaPoint χ Ω (fun g ↦ l ((R g).baseChange Ω x)) •
          regularOmegaPoint χ Z (fun g ↦ q ((T g).baseChange Ω m)) := by
    rw [hF]
    exact regular_omega_product_eval χ hr hf
  calc
    q ((regularOperator (regularPointMap χ M) T) z) =
        regularOmegaPoint χ Z (fun g ↦ q ((T g).baseChange Ω z)) :=
      (regular_omega_translate χ T hT z q).symm
    _ = regularOmegaPoint χ Ω (fun g ↦ l ((R g).baseChange Ω x)) •
          regularOmegaPoint χ Z (fun g ↦ q ((T g).baseChange Ω m)) := hprod
    _ = l ((regularOperator (regularPointMap χ Y) R) x) •
          q ((regularOperator (regularPointMap χ M) T) m) := by
      rw [regular_omega_translate χ R hR x l,
        regular_omega_translate χ T hT m q]

end BMSZ.Theory.LeviExtension.CompactBase
