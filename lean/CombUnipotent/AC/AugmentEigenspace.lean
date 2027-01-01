import CombUnipotent.AC.AugmentObjects

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- Every compact eigenspace is stable under the commuting image. -/
theorem eigenspace_stable (M : Pair s) (hc : Commuting M) (g : G) (z : ℂ) :
    M.action.Stable ((M.action.K g).eigenspace z) := by
  intro h x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  have hcomm := DFunLike.congr_fun (hc g h).eq x
  simp only [mul_apply_eq_comp, LinearMap.comp_apply] at hcomm
  rw [hcomm, hx, map_smul]

end BMSZ.AC.PacketDescent.Augmentation
