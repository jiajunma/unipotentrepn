import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.AugmentGenerator

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- The augmentation bound forces zero differential. -/
theorem zero_of_ideal_le (M : Pair s) (h : ideal Q ≤ M.action.fibre.ann) : M.action.D = 0 := by
  apply LinearMap.ext
  intro X
  apply LinearMap.ext
  intro x
  let Y : matrixLie Q := (show matrixLie Q from X)
  have hY : UniversalEnvelopingAlgebra.ι ℂ Y ∈ ideal Q := by
    rw [ideal, TwoSidedIdeal.mem_ker]
    exact epsilon_generator Y
  have hx := BMSZ.Theory.Annihilator.mem.mp (h hY) x
  rw [M.action.generator Y] at hx
  change M.action.D Y x = 0
  exact hx

end BMSZ.AC.PacketDescent.Augmentation
