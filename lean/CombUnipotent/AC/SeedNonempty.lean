import CombUnipotent.AC.SeedLine
import CombUnipotent.AC.SeedPacketCharacter
import CombUnipotent.AC.SeedMemberIdeal
import CombUnipotent.AC.SeedLineMember

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The full packet at each ideal and sector. -/
theorem packet_nonempty_iff (I : TwoSidedIdeal (UniversalEnvelopingAlgebra ℂ (matrixLie Q))) (χ : G → ℂ) :
    Nonempty (PacketClass I χ s) ↔ I = ⊥ ∧ (χ = 1 ∨ χ = inverseVacuum s) := by
  constructor
  · rintro ⟨u⟩
    obtain ⟨M, hm, hMu⟩ := class_representative u
    obtain ⟨a, ha, hMa⟩ := packet_character M hm
    refine ⟨ideal_eq_bot M hm, ?_⟩
    rw [← ha]
    exact a.property
  · rintro ⟨hI, hχ⟩
    subst I
    let a : Label s := ⟨χ, hχ⟩
    have hm : Member ⊥ χ (line a) := line_member a
    exact ⟨toClass ⊥ χ (line a) hm⟩

end BMSZ.AC.PacketDescent.Seed
