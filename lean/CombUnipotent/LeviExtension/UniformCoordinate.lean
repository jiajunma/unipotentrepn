import CombUnipotent.LeviExtension.LatticeParameterKernel
import CombUnipotent.LeviExtension.LatticeTensorFormula
import CombUnipotent.LeviExtension.UniformSpecial

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise
variable {A B C M U : Type} [CommRing A] [CommRing B] [CommRing C]
    [AddCommGroup M] [Module A M] [Module B M]
    [AddCommGroup U] [Module C U]
    {γ : A →+* B} {t : A} {J : Ideal A} {n : ℕ}

/-- The same power works in a chart in which the parameter has a new expression. -/
theorem uniform_coordinate [Algebra A C] (h : ∀ a : A, ∀ x : M, a • x = γ a • x)
    (hi : J ^ n ≤ RingHom.ker γ ⊔ Ideal.span {t}) (P : Submodule A M) {z : C}
    (hz : z = algebraMap A C t) :
    (Ideal.map (algebraMap A C) J) ^ n •
      (⊤ : Submodule C ((C ⊗[A] ↥P) ⧸
        (z • (⊤ : Submodule C (C ⊗[A] ↥P))))) = ⊥ := by
  subst z
  exact uniform_special (C := C) h hi P

end BMSZ.Theory.LeviExtension.Effective
