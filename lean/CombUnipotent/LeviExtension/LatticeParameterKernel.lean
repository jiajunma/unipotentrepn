import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Every kernel element annihilates the submodule P -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [Module B M] {γ : A →+* B} {t : A}
    {P : Submodule A M} {x y : M} {S : Set M}

/-- Every kernel element annihilates the submodule P. -/
theorem lattice_parameter_kernel (h : ∀ (a : A) (x : M), a • x = γ a • x) (P : Submodule A M) : RingHom.ker γ ≤ Module.annihilator A ↥P := by
  intro a ha
  have hγ : γ a = 0 := by simpa using ha
  apply Module.mem_annihilator.mpr
  intro z
  apply Subtype.ext
  change a • (z : M) = (0 : M)
  rw [h a (z : M), hγ, zero_smul]

end BMSZ.Theory.LeviExtension.Effective
