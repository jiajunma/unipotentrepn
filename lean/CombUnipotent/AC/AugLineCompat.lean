import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugmentScalar

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- A linear equivalence from the scalar line intertwines the two compact actions. -/
theorem scalar_equiv_compact (M : Pair s) (φ : G →* ℂ) (hφ : ∀ g : G, ∀ x : M.E, M.action.K g x = φ g • x) (e : ℂ ≃ₗ[ℂ] M.E) : ∀ g : G, ∀ x : ℂ, e (scalar φ g x) = M.action.K g (e x) := by
  intro g x
  calc
    e (scalar φ g x) = e (φ g • x) := by rw [scalar_apply, smul_eq_mul]
    _ = φ g • e x := e.map_smul (φ g) x
    _ = M.action.K g (e x) := (hφ g (e x)).symm

end BMSZ.AC.PacketDescent.Augmentation
