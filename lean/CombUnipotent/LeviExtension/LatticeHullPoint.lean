import CombUnipotent.LeviExtension.LatticeHullFinite
import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.LatticeParameterModule
import Mathlib.RingTheory.Finiteness.Basic

/-! # The orbit span is finitely generated over A -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A M G : Type} [CommRing A] [AddCommGroup M]
    [Module ℂ M] [Module A M] [Group G]
    {S : Set M} {P : Submodule A M}
    {D : G → End ℂ M}

/-- The orbit span is finitely generated over A. -/
theorem lattice_hull_point (hC : ∀ c : ℂ, ∃ a : A, ∀ x : M, c • x = a • x)
    (hf : ∀ x : M, FiniteDimensional ℂ ↥(Submodule.span ℂ (Set.range fun g : G ↦ D g x)))
    (x : M) :
    (Submodule.span A (Set.range fun g : G ↦ D g x)).FG := by
  exact lattice_hull_finite (S := Set.range (fun g : G ↦ D g x)) hC (hf x)

end BMSZ.Theory.LeviExtension.Effective
