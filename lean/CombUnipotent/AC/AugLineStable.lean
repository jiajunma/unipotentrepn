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

/-- Every span of one vector is stable under scalar compact operators. -/
theorem scalar_span_stable (M : Pair s) (φ : G →* ℂ) (hφ : ∀ g : G, ∀ x : M.E, M.action.K g x = φ g • x) (x : M.E) : M.action.Stable (Submodule.span ℂ ({x} : Set M.E)) := by
  intro g y hy
  rw [hφ g y]
  exact (Submodule.span ℂ ({x} : Set M.E)).smul_mem _ hy

end BMSZ.AC.PacketDescent.Augmentation
