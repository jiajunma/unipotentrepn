import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- A scalar action satisfying both coefficient tests defines a pair. -/
theorem exists_line_action (a : Label s χ) : ∃ A : HC s ℂ, A.K = scalar a.val ∧ A.D = 0 := by
  refine ⟨{ K := scalar a.val
            D := 0
            lie := by
              intro a b
              simp
            cov := by
              intro g a x
              simp
            reg := a.property.1
            diff := ?_ }, rfl, rfl⟩
  intro a'
  obtain ⟨c, hc0, hcont, hvel, hlast⟩ := a.property.2.1 a'
  refine ⟨c, hc0, hcont, hvel, ?_⟩
  intro x f
  simpa using hlast x f

end BMSZ.AC.PacketDescent.Augmentation
