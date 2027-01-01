import CombUnipotent.AC.AugmentObjects
import CombUnipotent.AC.PacketClassExact
import CombUnipotent.AC.AugmentCancel
import CombUnipotent.AC.AugLineModel
import CombUnipotent.AC.AugLineValue

attribute [local implicit_reducible] BMSZ.AC.PacketDescent.Augmentation.line

noncomputable section

namespace BMSZ.AC.PacketDescent.Augmentation

open Module ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis.SectionTen.Moment Fock OrbitFibre.Regular
open scoped Classical

attribute [local instance 2000] LieRing.ofAssociativeRing

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} {χ : G → ℂ}

/-- Two label lines are isomorphic exactly when their characters agree. -/
theorem line_same_iff (a b : Label s χ) : Same (line a) (line b) ↔ a = b := by
  constructor
  · rintro ⟨e, he⟩
    have h1 : e (1 : ℂ) ≠ (0 : (line b).E) := by
      intro h
      have h2 : e (1 : ℂ) = e (0 : ℂ) := by
        rw [map_zero]
        exact h
      have h3 : (1 : ℂ) = (0 : ℂ) := e.injective h2
      exact one_ne_zero h3
    apply Subtype.ext
    apply MonoidHom.ext
    intro g
    refine cancel_scalar (line b) (e (1 : ℂ)) h1 ?_
    simpa only [smul_eq_mul] using line_intertwiner_value a b e he g
  · intro h
    subst b
    apply same_refl

end BMSZ.AC.PacketDescent.Augmentation
