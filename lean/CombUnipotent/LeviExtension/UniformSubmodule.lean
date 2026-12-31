import CombUnipotent.LeviExtension.LatticeParameterKernel
import CombUnipotent.LeviExtension.LatticeTensorFormula

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise
variable {A B C M U : Type} [CommRing A] [CommRing B] [CommRing C]
    [AddCommGroup M] [Module A M] [Module B M]
    [AddCommGroup U] [Module C U]
    {γ : A →+* B} {t : A} {J : Ideal A} {n : ℕ}

/-- The power containment holds on every polynomial submodule. -/
theorem uniform_submodule (h : ∀ a : A, ∀ x : M, a • x = γ a • x) (hi : J ^ n ≤ RingHom.ker γ ⊔ Ideal.span {t}) (P : Submodule A M) : J ^ n ≤ Module.annihilator A ↥P ⊔ Ideal.span {t} := by exact le_trans hi (sup_le_sup (lattice_parameter_kernel (γ := γ) h P) le_rfl)

end BMSZ.Theory.LeviExtension.Effective
