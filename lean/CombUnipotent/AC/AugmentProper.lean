import CombUnipotent.AC.AugmentObjects

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The augmentation ideal is proper. -/
theorem ideal_proper : ideal Q ≠ ⊤ := by
  intro h
  have h1 : (1 : UniversalEnvelopingAlgebra ℂ (matrixLie Q)) ∈ ideal Q := by
    rw [h]
    simp
  have h0 : epsilon Q 1 = 0 :=
    (TwoSidedIdeal.mem_ker (epsilon Q)).mp h1
  simpa [epsilon] using h0

end BMSZ.AC.PacketDescent.Augmentation
