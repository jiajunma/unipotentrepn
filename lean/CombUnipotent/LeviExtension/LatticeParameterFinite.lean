import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import CombUnipotent.LeviExtension.LatticeParameterInduction
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # A finite A-span satisfies the power-clearing condition -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [Module B M] {γ : A →+* B} {t : A}
    {P : Submodule A M} {x y : M} {S : Set M}

/-- A finite A-span satisfies the power-clearing condition. -/
theorem lattice_parameter_finite [Module.Finite B M] (h : ∀ (a : A) (x : M), a • x = γ a • x) (hd : ∀ b : B, ∃ n : ℕ, ∃ a : A, b * γ t ^ n = γ a) : ∃ P : Submodule A M, Module.Finite A ↥P ∧ ∀ x : M, ∃ n : ℕ, t ^ n • x ∈ P := by
  classical
  have htop : (⊤ : Submodule B M).FG :=
    Module.finite_def.mp (inferInstance : Module.Finite B M)
  obtain ⟨S₀, hS₀fin, hS₀span⟩ := Submodule.fg_def.mp htop
  let P₀ : Submodule A M := Submodule.span A S₀
  have hP₀fg : P₀.FG := by
    rw [Submodule.fg_def]
    exact ⟨S₀, hS₀fin, rfl⟩
  have hPfin : Module.Finite A ↥P₀ := by
    rw [Module.finite_def, Submodule.fg_top]
    exact hP₀fg
  refine ⟨P₀, hPfin, ?_⟩
  intro x
  have hx : x ∈ Submodule.span B S₀ := by
    simp [hS₀span]
  have hS : S₀ ⊆ (P₀ : Set M) := by
    intro z hz
    change z ∈ Submodule.span A S₀
    exact Submodule.subset_span hz
  exact lattice_parameter_induction (P := P₀) (S := S₀) h hS hd hx

end BMSZ.Theory.LeviExtension.Effective
