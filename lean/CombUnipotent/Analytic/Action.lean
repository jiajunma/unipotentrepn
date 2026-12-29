import CombUnipotent.Analytic.Strings
import CombUnipotent.Cayley.Action

/-! # Comparison of the adjoint and Cayley actions -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
variable {h e f : L}

/-- The adjoint representation as the existing Cayley action. In particular
its `move` formula and nilpotence results apply without a change of Lie bracket. -/
def adjointAction (t : IsSl2Triple h e f) : BMSZ.Cayley.Action L where
  H := toEnd ℂ L L h
  E := toEnd ℂ L L e
  F := toEnd ℂ L L f
  ef x := by
    change ⁅e, ⁅f, x⁆⁆ - ⁅f, ⁅e, x⁆⁆ = ⁅h, x⁆
    rw [← lie_lie, t.lie_e_f]
  he x := by
    change ⁅h, ⁅e, x⁆⁆ - ⁅e, ⁅h, x⁆⁆ = (2 : ℂ) • ⁅e, x⁆
    rw [← lie_lie, t.lie_h_e_smul ℂ, smul_lie]
  hf x := by
    change ⁅h, ⁅f, x⁆⁆ - ⁅f, ⁅h, x⁆⁆ = (-2 : ℂ) • ⁅f, x⁆
    rw [← lie_lie, t.lie_lie_smul_f ℂ, neg_lie, smul_lie, neg_smul]

end BMSZ.Counting.Analytic
