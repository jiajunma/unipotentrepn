import CombUnipotent.Theory.SiegelTypesModels

/-! # Pointwise stabilizers in the oscillator and Heisenberg uniqueness -/

noncomputable section

namespace BMSZ.Theory.SiegelDeterminant
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

variable {n : ℕ}

theorem vanishes (v : Model n)
    (h : ∀ a : Point n, ∃ T : Implementer n, T.sym a = a ∧
      T.op (Vacuum.vector n) = Vacuum.vector n ∧ T.op v = -v) : v = 0 := by
  ext x
  let w := Vacuum.vector n
  let c := v x / w x
  have he : ‖(c • w + v) x‖ = ‖(c • w - v) x‖ := by
    apply Heisenberg.modulus
    intro a
    obtain ⟨T,ha,hw,hv⟩ := h a
    have ha' : T.op (c • w + v) = c • w - v := by
      rw [map_add,map_smul,show T.op w = w from hw,hv,sub_eq_add_neg]
    rw [← T.iso (rho a _) _,T.cov,ha,ha']
  have hw : w x ≠ 0 := norm_pos_iff.mp (gaussian_positive _)
  change ‖c * w x + v x‖ = ‖c * w x - v x‖ at he
  rw [show c * w x = v x from div_mul_cancel₀ _ hw,sub_self,norm_zero,norm_eq_zero,
    ← two_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

end BMSZ.Theory.SiegelDeterminant
