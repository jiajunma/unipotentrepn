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

/-- Every class in every sector is the class of a scalar line. -/
theorem classOf_surjective : Function.Surjective (classOf (s := s)) := by
  rintro ⟨χ, p⟩
  have hχ : χ = 1 ∨ χ = inverseVacuum s :=
    ((packet_nonempty_iff (s := s) ⊥ χ).mp ⟨p⟩).2
  let a : Label s := ⟨χ, hχ⟩
  refine ⟨a, ?_⟩
  unfold classOf
  change (⟨χ, toClass ⊥ χ (line a) (line_member a)⟩ : Sectors s) = ⟨χ, p⟩
  apply congrArg (fun z : PacketClass ⊥ χ s => (⟨χ, z⟩ : Sectors s))
  exact @Subsingleton.elim _ (packet_subsingleton (s := s) ⊥ χ) _ _

end BMSZ.AC.PacketDescent.Seed
