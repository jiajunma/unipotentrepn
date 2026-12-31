import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import CombUnipotent.LeviExtension.LatticeParameterFinite
import CombUnipotent.LeviExtension.LatticeParameterModule
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # Construct a finite lattice by clearing powers of t from B-coefficients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [Module B M] {γ : A →+* B} {t : A}
    {P : Submodule A M} {x y : M} {S : Set M}

/-- Construct a finite lattice by clearing powers of t from B-coefficients. -/
theorem lattice_parameter_formula [Module.Finite B M] (h : ∀ (a : A) (x : M), a • x = γ a • x) (hu : IsUnit (γ t)) (hd : ∀ b : B, ∃ n : ℕ, ∃ a : A, b * γ t ^ n = γ a) : ∃ P : Submodule A M, Module.Finite A ↥P ∧ IsLocalizedModule (Submonoid.powers t) P.subtype := by
  obtain ⟨P, hfin, hgen⟩ := lattice_parameter_finite h hd
  exact ⟨P, hfin, lattice_parameter_module h hu hgen⟩

end BMSZ.Theory.LeviExtension.Effective
