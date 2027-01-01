import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineInverse

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- The original compact curves test zero differential for the scalar character. -/
theorem scalar_flat (M : Pair s) (hD : M.action.D = 0) (φ : G →* ℂ) (e : ℂ ≃ₗ[ℂ] M.E) (he : ∀ g : G, ∀ x : ℂ, e (scalar φ g x) = M.action.K g (e x)) : Flat s φ := by
  intro a
  obtain ⟨c, hc0, hcont, hcoord, hderiv⟩ := M.action.diff a
  refine ⟨c, hc0, hcont, hcoord, ?_⟩
  intro x f
  simpa [hD, scalar_equiv_inverse M φ e he] using
    hderiv (e x) (f.comp e.symm.toLinearMap)

end BMSZ.AC.PacketDescent.Augmentation
