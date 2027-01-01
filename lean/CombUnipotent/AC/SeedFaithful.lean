import CombUnipotent.AC.SeedCharacters
import CombUnipotent.AC.SeedEnveloping

noncomputable section

namespace BMSZ.AC.PacketDescent.Seed

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable [Subsingleton V]

/-- The enveloping annihilator is zero for a nonzero seed. -/
theorem ann_eq_bot (M : Pair s) (hne : Nontrivial M.E) : M.action.fibre.ann = ⊥ := by
  apply le_antisymm
  · intro u hu
    obtain ⟨c, hc⟩ := enveloping_scalar Q u
    letI := hne
    obtain ⟨x, hx⟩ := exists_ne (0 : M.E)
    have hux : M.action.fibre.d u x = 0 :=
      BMSZ.Theory.Annihilator.mem.mp hu x
    rw [← hc, (M.action.fibre.d).commutes c] at hux
    have hcx : c • x = 0 := by
      change c • x = 0 at hux
      exact hux
    have hc0 : c = 0 := (smul_eq_zero.mp hcx).resolve_right hx
    have hu0 : u = 0 := by
      rw [← hc, hc0]
      simp
    simpa [hu0]
  · exact bot_le

end BMSZ.AC.PacketDescent.Seed
