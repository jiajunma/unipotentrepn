import CombUnipotent.LeviExtension.LatticeHullScalar
import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.LatticeParameterModule
import Mathlib.RingTheory.Finiteness.Basic

/-! # Finite complex generators become finite A generators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A M G : Type} [CommRing A] [AddCommGroup M]
    [Module ℂ M] [Module A M] [Group G]
    {S : Set M} {P : Submodule A M}
    {D : G → End ℂ M}

/-- Finite complex generators become finite A generators. -/
theorem lattice_hull_finite {A M : Type} [CommRing A] [AddCommGroup M] [Module ℂ M] [Module A M] {S : Set M} (hC : ∀ c : ℂ, ∃ a : A, ∀ x : M, c • x = a • x) (hs : FiniteDimensional ℂ ↥(Submodule.span ℂ S)) : (Submodule.span A S).FG := by
  classical
  have hVfg : (Submodule.span ℂ S).FG :=
    Module.Finite.iff_fg.mp hs
  obtain ⟨T, hTfinite, hTeq⟩ := Submodule.fg_def.mp hVfg
  have heq : Submodule.span A S = Submodule.span A T := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      intro x hx
      have hxC : x ∈ Submodule.span ℂ S := Submodule.subset_span hx
      have hxT : x ∈ Submodule.span ℂ T := by
        rw [hTeq]
        exact hxC
      exact lattice_hull_scalar (S := T) hC x hxT
    · apply Submodule.span_le.mpr
      intro y hy
      have hyT : y ∈ Submodule.span ℂ T := Submodule.subset_span hy
      have hyS : y ∈ Submodule.span ℂ S := by
        rw [← hTeq]
        exact hyT
      exact lattice_hull_scalar (S := S) hC y hyS
  exact Submodule.fg_def.mpr ⟨T, hTfinite, heq.symm⟩

end BMSZ.Theory.LeviExtension.Effective
