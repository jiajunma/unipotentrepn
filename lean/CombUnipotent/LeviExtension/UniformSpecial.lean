import CombUnipotent.LeviExtension.LatticeParameterKernel
import CombUnipotent.LeviExtension.LatticeTensorFormula
import CombUnipotent.LeviExtension.UniformSubmodule

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise
variable {A B C M U : Type} [CommRing A] [CommRing B] [CommRing C]
    [AddCommGroup M] [Module A M] [Module B M]
    [AddCommGroup U] [Module C U]
    {γ : A →+* B} {t : A} {J : Ideal A} {n : ℕ}

/-- The common exponent survives any scalar change and quotient by the parameter. -/
theorem uniform_special [Algebra A C] (h : ∀ a : A, ∀ x : M, a • x = γ a • x)
    (hi : J ^ n ≤ RingHom.ker γ ⊔ Ideal.span {t}) (P : Submodule A M) :
    (Ideal.map (algebraMap A C) J) ^ n •
      (⊤ : Submodule C ((C ⊗[A] ↥P) ⧸
        ((algebraMap A C t) • (⊤ : Submodule C (C ⊗[A] ↥P))))) = ⊥ := by
  exact lattice_tensor_formula (B := C) (M := ↥P) (uniform_submodule h hi P)

end BMSZ.Theory.LeviExtension.Effective
