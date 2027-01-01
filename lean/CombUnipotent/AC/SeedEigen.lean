import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedDifference

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- Existence of a character vector without a form or a finiteness hypothesis. -/
theorem exists_eigenvector (M : Pair s) (hne : Nontrivial M.E) :
    ∃ (a : Label s) (x : M.E), x ≠ 0 ∧ ∀ g : G, M.action.K g x = a.val g • x := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : M.E)
  by_cases hfix : ∀ g : G, M.action.K g x = x
  · refine ⟨⟨1, Or.inl rfl⟩, x, hx, ?_⟩
    intro g
    rw [hfix g]
    simp
  · obtain ⟨h, hh⟩ := not_forall.mp hfix
    refine ⟨⟨inverseVacuum s, Or.inr rfl⟩, M.action.K h x - x, sub_ne_zero.mpr hh, ?_⟩
    intro g
    exact compact_difference M x h g

end BMSZ.AC.PacketDescent.Seed
