import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedEigenSpan

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- A nonzero eigenvector in a simple seed generates the whole pair. -/
theorem eigen_surjective (M : Pair s) (hm : M.action.Irreducible) (a : Label s) (x : M.E) (hne : x ≠ 0) (hx : ∀ g : G, M.action.K g x = a.val g • x) : Function.Surjective (fun c : ℂ => c • x) := by
  have hinv := eigen_span M a x hx
  rcases hm.2 _ hinv with hbot | htop
  · exfalso
    apply hne
    have hxmem : x ∈ Submodule.span ℂ ({x} : Set M.E) :=
      Submodule.subset_span (Set.mem_singleton x)
    rw [hbot] at hxmem
    exact (Submodule.mem_bot ℂ).mp hxmem
  · intro y
    have hymem : y ∈ Submodule.span ℂ ({x} : Set M.E) := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hymem
    exact ⟨c, hc⟩

end BMSZ.AC.PacketDescent.Seed
