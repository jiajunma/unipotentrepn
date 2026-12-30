import CombUnipotent.LeviExtension.BaseInvariant
import Mathlib.RingTheory.Ideal.Operations

/-! # The identity fibre of a module of functions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase

variable {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]
    (B : Subalgebra ℂ (G → ℂ))

/-- Kernel of evaluation at the identity in a scalar function algebra. -/
def identityIdeal : Ideal B :=
  RingHom.ker ((Pi.evalAlgHom ℂ (fun _ : G ↦ ℂ) 1).comp B.val).toRingHom

/-- Products with the identity ideal vanish at the identity. -/
theorem identity_ideal_vanishes (F : Submodule B (G → U)) {x : G → U}
    (hx : x ∈ identityIdeal B • F) : x 1 = 0 := by
  refine Submodule.smul_induction_on (p := fun y ↦ y 1 = 0) hx ?_ ?_
  · intro b hb y _
    change b.val 1 = 0 at hb
    change b.val 1 • y 1 = 0
    rw [hb, zero_smul]
  · intro y z hy hz
    rw [Pi.add_apply, hy, hz, zero_add]

end BMSZ.Theory.LeviExtension.CompactBase
