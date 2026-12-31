import CombUnipotent.LeviExtension.LatticeHullSum
import CombUnipotent.LeviExtension.LatticeHullAction
import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.LatticeParameterModule
import Mathlib.RingTheory.Finiteness.Basic

/-! # Finite orbit-span reductions give a finitely generated stable A-submodule -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A M G : Type} [CommRing A] [AddCommGroup M]
    [Module ℂ M] [Module A M] [Group G]
    {S : Set M} {P : Submodule A M}
    {D : G → End ℂ M}

/-- Finite orbit-span reductions give a finitely generated stable A-submodule. -/
theorem lattice_hull_extend
    (hC : ∀ c : ℂ, ∃ a : A, ∀ x : M, c • x = a • x)
    (hf : ∀ x : M, FiniteDimensional ℂ ↥(Submodule.span ℂ (Set.range fun g : G ↦ D g x)))
    (hD : ∀ g : G, ∀ a : A, ∃ b : A, ∀ x : M, D g (a • x) = b • D g x)
    (h₁ : ∀ x : M, D 1 x = x)
    (hm : ∀ g h : G, ∀ x : M, D g (D h x) = D (h * g) x)
    (P : Submodule A M) (hp : Module.Finite A ↥P) :
    ∃ L : Submodule A M, P ≤ L ∧ Module.Finite A ↥L ∧
      ∀ g : G, ∀ x ∈ L, D g x ∈ L := by
  classical
  have hPfg : P.FG := by
    simpa only [Module.finite_def, Submodule.fg_top] using hp
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp hPfg
  refine ⟨Submodule.span A (⋃ x ∈ s, Set.range (fun g : G ↦ D g x)), ?_, ?_, ?_⟩
  · rw [← hspan]
    apply Submodule.span_le.mpr
    intro y hy
    apply Submodule.subset_span
    refine Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, ?_⟩⟩
    exact ⟨1, h₁ y⟩
  · have hfg := lattice_hull_sum (S := s) hC hf hs
    simpa only [Module.finite_def, Submodule.fg_top] using hfg
  · exact lattice_hull_action (S := s) hD hm

end BMSZ.Theory.LeviExtension.Effective
