import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedLie

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The eigenline is an invariant submodule. -/
theorem eigen_span (M : Pair s) (a : Label s) (x : M.E) (hx : ∀ g : G, M.action.K g x = a.val g • x) : M.action.Invariant (Submodule.span ℂ ({x} : Set M.E)) := by
  constructor
  · intro g y hy
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    have hbase : x ∈ Submodule.span ℂ ({x} : Set M.E) :=
      Submodule.subset_span (by simp)
    have hmem : a.val g • x ∈ Submodule.span ℂ ({x} : Set M.E) :=
      Submodule.smul_mem _ _ hbase
    simpa only [map_smul, hx] using
      (Submodule.smul_mem _ c hmem)
  · intro b y hy
    simp [lie_zero M]

end BMSZ.AC.PacketDescent.Seed
