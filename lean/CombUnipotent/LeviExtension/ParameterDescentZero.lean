import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # The annihilator hypothesis forces the scalar span to be bottom -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module TensorProduct
open scoped TensorProduct Pointwise
variable {A R B : Type} [CommRing A] [CommRing R] [CommRing B]
    {M : Type} [AddCommGroup M] [Module A M] {a : A}
    {I : Ideal A} {J : Ideal B}

/-- The annihilator hypothesis forces the scalar span to be bottom. -/
theorem parameter_descent_zero (h : I ≤ Module.annihilator A M) : I • (⊤ : Submodule A M) = ⊥ := by
  apply bot_unique
  apply Submodule.smul_le.mpr
  intro r hr x hx
  change r • x = 0
  exact Module.mem_annihilator.mp (h hr) x

end BMSZ.Theory.LeviExtension.Effective
