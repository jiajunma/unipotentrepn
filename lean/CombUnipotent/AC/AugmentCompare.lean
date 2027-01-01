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
variable {W : Type} [AddCommGroup W] [Module ℂ W] {T : ClassicalSpace W}

/-- Generator preserving maps preserve the scalar character. -/
theorem epsilon_comp (e : UniversalEnvelopingAlgebra ℂ (matrixLie Q) →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ (matrixLie T))
    (he : ∀ X : matrixLie Q, ∃ Y : matrixLie T,
      e (UniversalEnvelopingAlgebra.ι ℂ X) = UniversalEnvelopingAlgebra.ι ℂ Y) :
    (epsilon T).comp e = epsilon Q := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  obtain ⟨Y, hY⟩ := he X
  change epsilon T (e (UniversalEnvelopingAlgebra.ι ℂ X)) =
    epsilon Q (UniversalEnvelopingAlgebra.ι ℂ X)
  rw [hY, epsilon_generator, epsilon_generator]

end BMSZ.AC.PacketDescent.Augmentation
