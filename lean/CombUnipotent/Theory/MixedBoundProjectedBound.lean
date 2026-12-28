import CombUnipotent.Theory.MixedBoundProjectedCount
import CombUnipotent.Theory.MixedBoundGeometryGroup

/-! # A lower bound from a dominant projection of the maximal-ideal support -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) {r : ℕ} (a : Fin r → Coordinate B.V) (n : ℕ)


theorem projection_degree (h : Dominant B I a) {d : ℕ} (hg : Growth I d) : r ≤ d := by
  obtain ⟨C,hC⟩ := (growth_iff B I d).mp hg
  by_contra! ht
  let m := C * (r+1)^d
  have hh : (m+1)^(d+1) ≤ m * (m+1)^d :=
    calc
      (m+1)^(d+1) ≤ (m+1)^r := Nat.pow_le_pow_right (by omega) ht
      _ ≤ size I B.V (r*m) := projection_count B I a m h
      _ ≤ C*(r*m+1)^d := hC _
      _ ≤ C*((r+1)*(m+1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)
      _ = m*(m+1)^d := by rw [mul_pow,← mul_assoc]
  rw [pow_succ',add_mul,one_mul] at hh
  have hp : 0 < (m+1)^d := by positivity
  omega

variable {D : LocalData} [LocalAssumptions D] {S : Stage}
  (u : OrbitFrame S) (P : Central.Parameters D S) (F : Filtered S.R)

def Projected : Prop :=
  ∃ (k : ℕ) (a : Fin k → Coordinate F.V), dimension S u.orbit ≤ 2*(k:ℤ) ∧
    Dominant F P.left a

theorem projected_lower (h : Projected u P F) : Lower u P := by
  obtain ⟨k,z,he,hd⟩ := h
  intro d hg
  have := projection_degree F P.left z hd hg
  omega

end BMSZ.Theory.MixedBound
