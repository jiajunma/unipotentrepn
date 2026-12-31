import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.LatticeParameterModule
import Mathlib.RingTheory.Finiteness.Basic

/-! # Complex-span membership implies A-span membership when scalars are represented in A -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A M G : Type} [CommRing A] [AddCommGroup M]
    [Module ℂ M] [Module A M] [Group G]
    {S : Set M} {P : Submodule A M}
    {D : G → End ℂ M}

/-- Complex-span membership implies A-span membership when scalars are represented in A. -/
theorem lattice_hull_scalar (hC : ∀ c : ℂ, ∃ a : A, ∀ x : M, c • x = a • x) (x : M) (hx : x ∈ Submodule.span ℂ S) : x ∈ Submodule.span A S := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
      exact Submodule.subset_span hy
  | zero =>
      exact Submodule.zero_mem (Submodule.span A S)
  | add y z hy hz iy iz =>
      exact (Submodule.span A S).add_mem iy iz
  | smul c y hy iy =>
      obtain ⟨a, ha⟩ := hC c
      rw [ha y]
      exact (Submodule.span A S).smul_mem a iy

end BMSZ.Theory.LeviExtension.Effective
