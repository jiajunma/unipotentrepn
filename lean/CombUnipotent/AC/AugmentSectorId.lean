import CombUnipotent.AC.AugmentObjects

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- A prescribed kernel scalar one gives the identity operator. -/
theorem sector_identity {χ : G → ℂ} (M : Pair s) (hs : Sector χ M) (g : G) (hp : s.rep g = 1) (hv : χ g = 1) : M.action.K g = 1 := by
  apply LinearMap.ext
  intro x
  rw [hs g hp x, hv, one_smul]
  simp

end BMSZ.AC.PacketDescent.Augmentation
