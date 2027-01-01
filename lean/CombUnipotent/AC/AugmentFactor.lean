import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.AugmentGenerator

attribute [local implicit_reducible] BMSZ.AC.HC.fibre BMSZ.AC.matrixLie

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}

/-- A zero Lie action makes the enveloping action scalar. -/
theorem factor (M : Pair s) (h : M.action.D = 0) :
    M.action.fibre.d = (Algebra.ofId ℂ (Module.End ℂ M.E)).comp (epsilon Q) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change M.action.fibre.d (UniversalEnvelopingAlgebra.ι ℂ X) =
    (Algebra.ofId ℂ (Module.End ℂ M.E))
      (epsilon Q (UniversalEnvelopingAlgebra.ι ℂ X))
  calc
    M.action.fibre.d (UniversalEnvelopingAlgebra.ι ℂ X) =
        M.action.D X := M.action.generator X
    _ = 0 := by
      simpa using congrArg (fun f => f X) h
    _ = (Algebra.ofId ℂ (Module.End ℂ M.E))
        (epsilon Q (UniversalEnvelopingAlgebra.ι ℂ X)) := by
      rw [epsilon_generator X, map_zero]

end BMSZ.AC.PacketDescent.Augmentation
