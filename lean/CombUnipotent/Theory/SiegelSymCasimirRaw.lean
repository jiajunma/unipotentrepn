import CombUnipotent.Theory.SiegelCongruenceHighest
import CombUnipotent.Theory.GoodIntegralOscillatorCompactRootSum

/-! # The unshifted quadratic operator on symmetric polynomials -/

noncomputable section

namespace BMSZ.Theory.SiegelSymCasimir
open MvPolynomial
open scoped Classical ComplexConjugate
open GoodIntegral.OscillatorChoice.Rallis
open Fischer
open Fischer.Skew (basic opposite_basic opposite_plus field_basic field_plus
  row field_row opposite_row Entries Joint score score_single score_add
  Lead lead cut exclusion detected advance degree degree_eq scalar combine)
open SiegelSymmetric
open SiegelJacobi (entry entry_diag entry_swap minor minor_eq minors)
open Skew.Compact (column Adjacent liftWeight under recover strip shift_exists)
open SiegelCongruence
open Skew.Compact.Casimir (sum_fields field_zero bracket roots root_sum)

variable {n : ℕ} {x y : Fin n → ℤ} {p q : Poly (Slot (Fin n))}

def raw (w : Poly (Slot (Fin n))) :=
  ∑ r, ∑ t, field (row r t) (field (row t r) w)

theorem self : pairing (raw p) q = pairing p (raw q) := by
  simp only [raw,sum_left,sum_right]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  rw [field_transpose,opposite_row,field_transpose,opposite_row]

theorem preserves {U : Submodule ℂ (Poly (Slot (Fin n)))} (hu : Proj.Stable U)
    (hp : p ∈ U) : raw p ∈ U :=
  U.sum_mem fun r _ ↦ U.sum_mem fun t _ ↦ hu r t _ (hu t r _ hp)

def part (x : Fin n → ℤ) (r t : Fin n) :=
  (if r = t then (2*x r)^2 else 0) +
    (if r < t then 2*(x r - x t) else 0)

def value (x : Fin n → ℤ) := ∑ r, ∑ t, part x r t

theorem piece (h : Model p x) (r t : Fin n) :
    field (row r t) (field (row t r) p) = (part x r t : ℂ) • p := by
  rcases lt_trichotomy r t with hr|rfl|hr
  · have hb := bracket r t p
    rw [h.raise _ _ hr.le hr.ne,field_zero,sub_zero,h.degree,h.degree,← sub_smul] at hb
    rw [hb,part,ite_eq_right hr.ne,ite_eq_left hr,zero_add,Int.cast_mul,Int.cast_ofNat,
      Int.cast_sub,mul_sub]
  · rw [h.degree,Skew.Pf.field_scale,h.degree,smul_smul]
    simp [part,pow_two]
  rw [h.raise _ _ hr.le hr.ne,field_zero]
  simp [part,hr.ne',hr.not_gt]

theorem eigen (h : Model p x) : raw p = (value x : ℂ) • p := by
  simp only [raw,piece h,value,Int.cast_sum,Finset.sum_smul]

end BMSZ.Theory.SiegelSymCasimir
