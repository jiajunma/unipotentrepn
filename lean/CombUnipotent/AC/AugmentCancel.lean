import CombUnipotent.AC.AugmentObjects

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- A scalar acting on a nonzero vector is determined by its value. -/
theorem cancel_scalar (M : Pair s) (x : M.E) (hx : x ≠ 0) {c d : ℂ} (h : c • x = d • x) : c = d := by
  have h' : (c - d) • x = 0 := by
    rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hx)

end BMSZ.AC.PacketDescent.Augmentation
