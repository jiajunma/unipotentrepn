import CombUnipotent.LeviExtension.LatticeParameterUnit
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-! # The cleared powers localize the submodule inclusion -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A B M : Type} [CommRing A] [CommRing B] [AddCommGroup M]
    [Module A M] [Module B M] {γ : A →+* B} {t : A}
    {P : Submodule A M} {x y : M} {S : Set M}

/-- The cleared powers localize the submodule inclusion. -/
theorem lattice_parameter_module (h : ∀ (a : A) (x : M), a • x = γ a • x) (hu : IsUnit (γ t)) (hP : ∀ x : M, ∃ n : ℕ, t ^ n • x ∈ P) : IsLocalizedModule (Submonoid.powers t) P.subtype := by
  refine { map_units := lattice_parameter_unit h hu, surj := ?_, exists_of_eq := ?_ }
  · intro y
    obtain ⟨n, hn⟩ := hP y
    refine ⟨(⟨t ^ n • y, hn⟩, ⟨t ^ n, ⟨n, rfl⟩⟩), ?_⟩
    rfl
  · intro x₁ x₂ hxx
    have hx : x₁ = x₂ := by
      apply Subtype.ext
      exact hxx
    subst x₂
    exact ⟨1, rfl⟩

end BMSZ.Theory.LeviExtension.Effective
