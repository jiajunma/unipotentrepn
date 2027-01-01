import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.AugmentBound
import CombUnipotent.AC.AugmentScalarAction

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The annihilator of a nonzero pair with zero differential. -/
theorem ann_eq (M : Pair s) (hne : Nontrivial M.E) (h : M.action.D = 0) :
    M.action.fibre.ann = ideal Q := by
  apply le_antisymm
  · intro u hu
    change u ∈ TwoSidedIdeal.ker (epsilon Q)
    apply (TwoSidedIdeal.mem_ker (epsilon Q)).mpr
    haveI := hne
    obtain ⟨x, hx⟩ := exists_ne (0 : M.E)
    have hkill : M.action.fibre.d u x = 0 :=
      BMSZ.Theory.Annihilator.mem.mp hu x
    have hsmul : epsilon Q u • x = 0 := by
      rw [← apply_of_zero M h u x]
      exact hkill
    rcases smul_eq_zero.mp hsmul with hu0 | hx0
    · exact hu0
    · exact (hx hx0).elim
  · exact (ideal_le_iff M).mpr h

end BMSZ.AC.PacketDescent.Augmentation
