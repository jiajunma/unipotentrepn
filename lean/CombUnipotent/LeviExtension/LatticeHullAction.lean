import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.LatticeParameterModule
import Mathlib.RingTheory.Finiteness.Basic

/-! # The A-span of the S-generated D-orbits is invariant under every D g -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A M G : Type} [CommRing A] [AddCommGroup M]
    [Module ℂ M] [Module A M] [Group G]
    {S : Set M} {P : Submodule A M}
    {D : G → End ℂ M}

/-- The A-span of the S-generated D-orbits is invariant under every D g. -/
theorem lattice_hull_action
    (hD : ∀ g : G, ∀ a : A, ∃ b : A, ∀ x : M, D g (a • x) = b • D g x)
    (hm : ∀ g h : G, ∀ x : M, D g (D h x) = D (h*g) x) :
    ∀ g : G, ∀ x ∈ Submodule.span A (⋃ x ∈ S, Set.range fun g : G ↦ D g x),
      D g x ∈ Submodule.span A (⋃ x ∈ S, Set.range fun g : G ↦ D g x) := by
  intro g
  let U : Set M := (⋃ x ∈ S, Set.range fun h : G ↦ D h x)
  let W : Submodule A M := Submodule.span A U
  let T : Submodule A M :=
    { carrier := {x | D g x ∈ W}
      zero_mem' := by
        change D g 0 ∈ W
        rw [map_zero]
        exact W.zero_mem
      add_mem' := by
        intro x y hx hy
        change D g x ∈ W at hx
        change D g y ∈ W at hy
        change D g (x + y) ∈ W
        rw [map_add]
        exact W.add_mem hx hy
      smul_mem' := by
        intro a x hx
        change D g x ∈ W at hx
        change D g (a • x) ∈ W
        obtain ⟨b, hb⟩ := hD g a
        rw [hb x]
        exact W.smul_mem b hx }
  have hUT : U ⊆ (T : Set M) := by
    intro u hu
    change D g u ∈ W
    change u ∈ (⋃ x ∈ S, Set.range fun h : G ↦ D h x) at hu
    rcases Set.mem_iUnion.mp hu with ⟨x₀, hu⟩
    rcases Set.mem_iUnion.mp hu with ⟨hx₀, hu⟩
    obtain ⟨h, hu⟩ := hu
    rw [← hu, hm g h x₀]
    apply Submodule.subset_span
    change D (h * g) x₀ ∈ (⋃ x ∈ S, Set.range fun h' : G ↦ D h' x)
    apply Set.mem_iUnion.mpr
    refine ⟨x₀, ?_⟩
    apply Set.mem_iUnion.mpr
    refine ⟨hx₀, ?_⟩
    exact ⟨h * g, rfl⟩
  have hWT : W ≤ T := by
    apply Submodule.span_le.mpr
    exact hUT
  intro x hx
  have hxW : x ∈ W := hx
  have hxT : x ∈ T := hWT hxW
  exact hxT

end BMSZ.Theory.LeviExtension.Effective
