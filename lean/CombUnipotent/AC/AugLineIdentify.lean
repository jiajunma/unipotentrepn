import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineEquiv
import CombUnipotent.AC.AugLineK
import CombUnipotent.AC.AugLineD

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- An actual scalar member is isomorphic to its tested line. -/
theorem same_of_scalar (M : Pair s) (hD : M.action.D = 0) (hs : CompactSimple M) (a : Label s χ) (hφ : ∀ g : G, ∀ x : M.E, M.action.K g x = a.val g • x) : Same (line a) M := by
  obtain ⟨e⟩ := scalar_equiv M hs a.val hφ
  refine ⟨e, ⟨?_, ?_⟩⟩
  · intro g
    change ∀ x : ℂ, e.toLinearMap ((line a).action.K g x) = M.action.K g (e.toLinearMap x)
    intro x
    rw [line_action a g x, hφ]
    rw [← smul_eq_mul]
    exact e.toLinearMap.map_smul (a.val g) x
  · intro b x
    simp [line_lie a, hD]

end BMSZ.AC.PacketDescent.Augmentation
