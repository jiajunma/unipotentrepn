import CombUnipotent.LeviExtension.SymbolPoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # The two generators of the unit symbol ideal -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns MvPolynomial

/-- A polynomial differs from its value at the symbol point by the two displayed multiples. -/
theorem point_polynomial (p : Plane) :
  ∃ a b : Plane, p = C (eval ![0,1] p) + Columns.t * a + (Columns.s - 1) * b := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, hp⟩ := hp
    obtain ⟨c, d, hq⟩ := hq
    refine ⟨a + c, b + d, ?_⟩
    rw [map_add, map_add]
    calc
      p + q =
          (C (eval ![0, 1] p) + Columns.t * a + (Columns.s - 1) * b) +
          (C (eval ![0, 1] q) + Columns.t * c + (Columns.s - 1) * d) :=
        congrArg₂ (· + ·) hp hq
      _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨a, b, hp⟩ := hp
    fin_cases i
    · refine ⟨p, 0, ?_⟩
      simp [Columns.t, MvPolynomial.eval_X, mul_comm]
    · refine ⟨a, b + p, ?_⟩
      rw [map_mul, MvPolynomial.eval_X]
      change p * Columns.s = C (eval ![0, 1] p * 1) + Columns.t * a + (Columns.s - 1) * (b + p)
      rw [mul_one]
      calc
        p * Columns.s = p + (Columns.s - 1) * p := by ring
        _ = (C (eval ![0, 1] p) + Columns.t * a + (Columns.s - 1) * b) +
            (Columns.s - 1) * p :=
          congrArg (fun x : Plane ↦ x + (Columns.s - 1) * p) hp
        _ = _ := by ring

end BMSZ.Theory.LeviExtension.CompactLift
