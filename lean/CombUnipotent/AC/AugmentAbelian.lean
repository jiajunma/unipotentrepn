import CombUnipotent.AC.AugmentObjects

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- An abelian compact group gives commutation before taking any quotient. -/
theorem commuting_of_abelian (M : Pair s) (hc : ∀ g h : G, g * h = h * g) : Commuting M := by
  intro g h
  change M.action.K g * M.action.K h = M.action.K h * M.action.K g
  rw [← map_mul, ← map_mul, hc g h]

end BMSZ.AC.PacketDescent.Augmentation
