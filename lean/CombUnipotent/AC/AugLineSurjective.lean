import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineStable

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- A nonzero vector generates the whole compact simple module when the action is scalar. -/
theorem scalar_span_surjective (M : Pair s) (hs : CompactSimple M) (φ : G →* ℂ) (hφ : ∀ g : G, ∀ x : M.E, M.action.K g x = φ g • x) (x : M.E) (hx : x ≠ 0) :
    Function.Surjective (LinearMap.toSpanSingleton ℂ M.E x) := by
  have hstable : M.action.Stable (Submodule.span ℂ ({x} : Set M.E)) :=
    scalar_span_stable M φ hφ x
  rcases hs.2 _ hstable with hbot | htop
  · have hxmem : x ∈ Submodule.span ℂ ({x} : Set M.E) :=
      Submodule.subset_span (Set.mem_singleton x)
    rw [hbot] at hxmem
    exact (hx (by simpa using hxmem)).elim
  · intro y
    have hy : y ∈ Submodule.span ℂ ({x} : Set M.E) := by
      rw [htop]
      exact Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    change c • x = y
    exact hc

end BMSZ.AC.PacketDescent.Augmentation
