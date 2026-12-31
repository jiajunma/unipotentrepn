import CombUnipotent.LeviExtension.LatticeHullPoint
import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.LatticeParameterModule
import Mathlib.RingTheory.Finiteness.Basic

/-! # Finite generation over A follows from finite complex orbit spans and finite induction on S -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
variable {A M G : Type} [CommRing A] [AddCommGroup M]
    [Module ℂ M] [Module A M] [Group G]
    {S : Set M} {P : Submodule A M}
    {D : G → End ℂ M}

/-- Finite generation over A follows from finite complex orbit spans and finite induction on S. -/
theorem lattice_hull_sum (hC : ∀ c : ℂ, ∃ a : A, ∀ x : M, c • x = a • x) (hf : ∀ x : M, FiniteDimensional ℂ ↥(Submodule.span ℂ (Set.range fun g : G ↦ D g x))) (hs : S.Finite) : (Submodule.span A (⋃ x ∈ S, Set.range fun g : G ↦ D g x)).FG := by
  classical
  have hsingle : ∀ x₀ : M, (Submodule.span A (Set.range fun g : G ↦ D g x₀)).FG :=
    fun x₀ ↦ lattice_hull_point hC hf x₀
  have hfin : ∀ t : Finset M,
      (Submodule.span A
        (⋃ x ∈ (↑t : Set M), Set.range fun g : G ↦ D g x)).FG := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        refine Submodule.fg_def.mpr ⟨∅, ?_⟩
        simp
    | insert x₀ t hxt ih =>
        have hU :
            (⋃ x ∈ (↑(insert x₀ t) : Set M), Set.range fun g : G ↦ D g x) =
              (Set.range fun g : G ↦ D g x₀) ∪
                (⋃ x ∈ (↑t : Set M), Set.range fun g : G ↦ D g x) := by
          ext y
          simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_coe,
            Finset.mem_insert]
          aesop
        rw [hU, Submodule.span_union]
        exact (hsingle x₀).sup ih
  have hS := hfin hs.toFinset
  rwa [hs.coe_toFinset] at hS

end BMSZ.Theory.LeviExtension.Effective
