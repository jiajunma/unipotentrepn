import CombUnipotent.Howe.ScalarShift

/-! # Passing to a neighboring highest vector at the actual parameter -/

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

open Proj

variable {n : ℕ} {x y : Fin n → ℤ}

/-- The argument of the slope is twice the shift, including for odd arguments. -/
def shiftDirection (r a : ℤ) (i : Fin n) (p : Poly (Slot (Fin n))) :=
  2 * quadratic i p + ((r:ℂ)/2 - 2*a) • (edge i * p)

/-- The nonzero coefficient detects a vector in every row-stable subspace
containing the direction. The common determinant shift belongs to the pair. -/
theorem shift_arrow {r : ℤ} {i : Fin n} (h : Adjacent x y i)
    (he : 4*x i + r - 2*i.val ≠ 0) :
    ∃ a p q, Model p (liftWeight x a) ∧ Model q (liftWeight y a) ∧
      ∀ U : Submodule ℂ (Poly (Slot (Fin n))), Stable U →
        shiftDirection r a i p ∈ U → q ∈ U := by
  obtain ⟨a,p,q,hp,hq,hn⟩ := adjacent_pair h
  have hm : jump 0 a i p + (2*(r:ℂ)) • (edge i * p) ∈ space n := (space n).add_mem (jump_mem 0 a i hp.sym)
    ((space n).smul_mem (2*(r:ℂ)) (sym_mul (at_entry i i) hp.sym))
  refine ⟨a,p,q,hp,hq,fun U hu ht ↦ detect' hu hq ?_ hm ?_⟩
  · rw [shift_jump _ _ _ hp.sym]
    exact U.smul_mem _ ht
  rw [shift_pair h hp hq,edge,entry_diag,mul_comm (X _),← Fischer.adjoint]
  have hc : 4*(x i:ℂ) + r - 2*i.val ≠ 0 := by exact_mod_cast he
  refine mul_ne_zero (mul_ne_zero (by norm_num) hc) (fun h₀ ↦ ?_)
  change pairing (pderiv (diagonal i) q) p = 0 at h₀
  rw [h₀,Complex.zero_re] at hn
  exact lt_irrefl _ hn

end BMSZ.Theory.SiegelSymCasimir
