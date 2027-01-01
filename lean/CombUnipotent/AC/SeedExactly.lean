import CombUnipotent.AC.SeedSectors
import CombUnipotent.AC.SeedNonempty
import CombUnipotent.AC.SeedQuotient

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The unique class criterion at an arbitrary ideal and prescribed sector. -/
theorem unique_iff (I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) (χ : G → ℂ) :
    (∃! _u : PacketClass I χ s, True) ↔ I = ⊥ ∧ (χ = 1 ∨ χ = inverseVacuum s) := by
  constructor
  · intro h
    obtain ⟨u, _⟩ := h
    apply (packet_nonempty_iff I χ).mp
    exact ⟨u⟩
  · intro h
    have hne : Nonempty (PacketClass I χ s) := (packet_nonempty_iff I χ).mpr h
    obtain ⟨u⟩ := hne
    haveI : Subsingleton (PacketClass I χ s) := packet_subsingleton I χ
    refine ⟨u, trivial, ?_⟩
    intro v _
    exact Subsingleton.elim v u

end BMSZ.AC.PacketDescent.Seed
