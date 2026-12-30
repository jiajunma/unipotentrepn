import CombUnipotent.Cartans.RealMatrixQNeutral
import CombUnipotent.Theory.CentralPoint

/-! # How to choose the two central characters independently of their input order -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum Standard
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}
open Theory Theory.Central Analysis.SectionTen
open Construction
variable {D : LocalData} {S : InductionStep.Stage} (P : Parameters D S)

/-- This only changes the extension of the invariant character. -/
def exchange : Parameters D S where
  presentation := P.presentation
  F := P.F
  input := P.input
  χ := P.F.other P.χ
  eval z := (P.F.other_inv _ z).trans (P.eval z)
  coordinate := by rw [P.F.other_w,neg_sq,P.coordinate]

theorem exchange_value : (exchange P).χ (exchange P).F.w = -P.χ P.F.w :=
  P.F.other_w _

def target (xs : DualPart) : ℂ := (-1:ℂ)^(xs.sum / 4) * Pfaffian.value xs

def register : Parameters D S := if P.χ P.F.w = target S.rows then P else exchange P

theorem target_square (xs : DualPart) : target xs ^ 2 = Pfaffian.value xs ^ 2 := by
  rw [target,mul_pow,← pow_mul,mul_comm (xs.sum/4) 2,pow_mul]
  simp

theorem register_value (hk : S.sig.kind = .Dstar) (hn : S.rows ≠ []) :
    (register P).χ (register P).F.w = target S.rows := by
  have he := P.coordinate
  rw [ite_eq_left ⟨Or.inr hk,hn⟩,← target_square] at he
  unfold register
  split
  · assumption
  · rename_i h
    rw [exchange_value,(sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left h,neg_neg]

theorem register_left (he : P.χ P.F.w = target S.rows) : register P = P :=
  ite_eq_left he

theorem register_switch (he : P.χ P.F.w ≠ target S.rows) : register P = exchange P :=
  ite_eq_right he

end BMSZ.Counting.RealMatrix.QuaternionOrientation
