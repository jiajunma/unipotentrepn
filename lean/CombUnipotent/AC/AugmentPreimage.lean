import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.AugmentCompare

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q}
variable {W : Type} [AddCommGroup W] [Module ℂ W] {T : ClassicalSpace W}

/-- Membership is preserved and reflected under the comparison. -/
theorem mem_transfer
    (e : UniversalEnvelopingAlgebra ℂ (matrixLie Q) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (matrixLie T))
    (he : ∀ X : matrixLie Q, ∃ Y : matrixLie T,
      e (UniversalEnvelopingAlgebra.ι ℂ X) = UniversalEnvelopingAlgebra.ι ℂ Y)
    (u : UniversalEnvelopingAlgebra ℂ (matrixLie Q)) :
    e u ∈ ideal T ↔ u ∈ ideal Q := by
  simp only [ideal, TwoSidedIdeal.mem_ker]
  have h := congrArg (fun f => f u) (epsilon_comp e he)
  have hval : epsilon T (e u) = epsilon Q u := by
    simpa only [AlgHom.comp_apply] using h
  rw [hval]

end BMSZ.AC.PacketDescent.Augmentation
