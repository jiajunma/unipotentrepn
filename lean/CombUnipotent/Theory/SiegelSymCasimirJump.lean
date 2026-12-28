import CombUnipotent.Theory.SiegelSymCasimirCoordinate

/-! # The shifted commutator and the symmetric derivative -/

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

def jump (b a : ℤ) (i : Fin n) (p : Poly (Slot (Fin n))) :=
  raw (edge i * p) - edge i * raw p + (shift n b a : ℂ) • (edge i * p)

def direction (b a : ℤ) (i : Fin n) (p : Poly (Slot (Fin n))) :=
  2 * quadratic i p + ((b:ℂ) - 2*a) • (edge i * p)

theorem jump_mem (b a : ℤ) (i : Fin n) (hp : Symmetric p) : jump b a i p ∈ space n := by
  have he := sym_mul (at_entry i i) hp
  exact (space n).add_mem ((space n).sub_mem (preserves (stable n) he)
    (sym_mul (at_entry _ _) (preserves (stable n) hp))) ((space n).smul_mem _ he)

theorem formula (b a : ℤ) (i : Fin n) (hp : Symmetric p) :
    jump b a i p = (4:ℂ) • direction b a i p := by
  rw [jump,expand,direction,raw_entry,mixed_entry hp,shift]
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_natCast,Int.cast_one,
    Int.cast_ofNat,smul_eq_C_mul,map_ofNat,map_mul,map_add,map_natCast,map_intCast,map_sub,map_one]
  ring

variable {a : ℤ} {i : Fin n} (h : Adjacent x y i)
  (hp : Model p (liftWeight x a)) (hq : Model q (liftWeight y a))

include h hp hq

theorem pair_jump (b : ℤ) :
    pairing q (jump b a i p) =
      4 * (2*(x i:ℂ) + b - i.val) * pairing q (edge i * p) := by
  have he (v w) : pairing q (v-w) = pairing q v - pairing q w := by
    rw [eq_sub_iff_add_eq,← add_right,sub_add_cancel]
  rw [jump,add_right,he,← self,eigen hp,eigen hq,mul_smul_comm,smul_left,smul_right,
    smul_right,map_intCast,map_intCast]
  have hu : (value (liftWeight y a):ℂ) - value (liftWeight x a) + shift n b a =
      4 * (2*(x i:ℂ) + b - i.val) := by
    exact_mod_cast coefficient h b a
  rw [← hu]
  ring

end BMSZ.Theory.SiegelSymCasimir
