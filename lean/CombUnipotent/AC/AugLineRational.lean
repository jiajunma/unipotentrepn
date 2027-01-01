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

/-- The scalar character inherits rational coefficients on both vacuum terms. -/
theorem scalar_rational (M : Pair s) (φ : G →* ℂ) (e : ℂ ≃ₗ[ℂ] M.E) (he : ∀ g : G, ∀ x : ℂ, e (scalar φ g x) = M.action.K g (e x)) : BMSZ.AC.Rational s (scalar φ) := by
  intro x
  obtain ⟨A, B, hA, hB, h⟩ := M.action.reg (e x)
  refine ⟨fun z => e.symm.toLinearMap (A z),
    fun z => e.symm.toLinearMap (B z),
    hA.post e.symm.toLinearMap, hB.post e.symm.toLinearMap, ?_⟩
  intro g
  change s.vacuum g • scalar φ g x =
    e.symm (A (Infinitesimal.point (s.rep g).toLinearMap)) +
      s.vacuum g • e.symm (B (Infinitesimal.point (s.rep g).toLinearMap))
  have hg := congrArg (fun y => e.symm y) (h g)
  simp only [map_add, map_smul] at hg
  rw [scalar_equiv_inverse M φ e he g x] at hg
  exact hg

end BMSZ.AC.PacketDescent.Augmentation
