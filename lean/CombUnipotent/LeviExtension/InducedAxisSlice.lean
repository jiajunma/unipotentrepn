import CombUnipotent.LeviExtension.InducedAxisGrade
import CombUnipotent.LeviExtension.InducedAxisFixed
import CombUnipotent.LeviExtension.InducedAxisSkew
import CombUnipotent.LeviExtension.InducedAxisInverse
import CombUnipotent.LeviExtension.InducedAxisAdjoint
import CombUnipotent.LeviExtension.InducedAxisModel
import CombUnipotent.LeviExtension.InducedLeviModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Set
open scoped Classical

variable {H κ : Type} [Group H] [Fintype κ] [DecidableEq κ]

/-- The sandwich preserves the real skew slice at every grade. -/
theorem levi_action_slice (l : κ → ℤ) (C s : Matrix κ κ ℂ →ₗ[ℝ] Matrix κ κ ℂ) (hc : C 1 = 1) (hs : s 1 = 1) (hgs : ∀ j x, radicalGrade l j x → radicalGrade l j (s x)) (hC : ∀ a b, C (a * b) = C a * C b) (hS : ∀ a b, s (a * b) = s b * s a) (d : Matrix κ κ ℂ) (hd : leviDiagonal l C s d) (j : ℤ) (x : Matrix κ κ ℂ) (hx : radicalSlice l j C s x) : radicalSlice l j C s (leviSandwich d (s d) x) := by
  have h := levi_action_inverse l C s hc hs hgs hC hS d hd
  exact ⟨levi_action_grade l d (s d) hd.1 h.1 j x hx.1,
    levi_action_real C s hC d (s d) hd.2.1 h.2.1 x hx.2.1,
    levi_action_skew C s hS d (s d) rfl (levi_action_adjoint_inverse l C s hs hS d hd) x hx.2.2⟩

end BMSZ.Theory.LeviExtension
