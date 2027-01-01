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

/-- Pulling the compact action back by the inverse gives the scalar operator. -/
theorem scalar_equiv_inverse (M : Pair s) (φ : G →* ℂ) (e : ℂ ≃ₗ[ℂ] M.E) (he : ∀ g : G, ∀ x : ℂ, e (scalar φ g x) = M.action.K g (e x)) : ∀ g : G, ∀ x : ℂ, e.symm (M.action.K g (e x)) = scalar φ g x := by
  intro g x
  rw [← he g x]
  exact e.symm_apply_apply _

end BMSZ.AC.PacketDescent.Augmentation
