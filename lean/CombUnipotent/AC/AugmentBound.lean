import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.AugmentZero
import CombUnipotent.AC.AugmentScalarAction

attribute [local implicit_reducible] BMSZ.AC.HC.fibre

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The augmentation condition is equivalent to the vanishing differential. -/
theorem ideal_le_iff (M : Pair s) : ideal Q ≤ M.action.fibre.ann ↔ M.action.D = 0 := by
  constructor
  · intro h
    exact zero_of_ideal_le M h
  · intro h u hu
    apply BMSZ.Theory.Annihilator.mem.mpr
    intro x
    have hu' : u ∈ TwoSidedIdeal.ker (epsilon Q) := hu
    have he : epsilon Q u = 0 :=
      (TwoSidedIdeal.mem_ker (epsilon Q)).mp hu'
    rw [apply_of_zero M h u x, he, zero_smul]

end BMSZ.AC.PacketDescent.Augmentation
