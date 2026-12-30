import CombUnipotent.LeviExtension.TensorFunctions

/-! # Reading a basis coordinate commutes with pointwise tensor evaluation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open Effective

variable {G U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {A : Subalgebra ℂ (G → ℂ)} {Ω : Type} [Field Ω] [Algebra ℂ Ω]

/-- Reading a basis coordinate commutes with pointwise tensor evaluation. -/
theorem tensor_functions_coefficients {ι : Type} [DecidableEq ι]
    (b : Basis ι ℂ U) (t : A ⊗[ℂ] U) (i : ι) (g : G) :
    (TensorProduct.equivFinsuppOfBasisRight b t i).val g =
      b.coord i (tensorFunctions A U t g) := by
  induction t with
  | tmul a u =>
    rw [TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply]
    change b.repr u i * a.val g = b.coord i (a.val g • u)
    rw [map_smul, Basis.coord_apply, smul_eq_mul, mul_comm]
  | add x y hx hy =>
    rw [map_add, Finsupp.add_apply, map_add, Pi.add_apply, map_add]
    exact congrArg₂ (· + ·) hx hy

end BMSZ.Theory.LeviExtension.CompactBase
