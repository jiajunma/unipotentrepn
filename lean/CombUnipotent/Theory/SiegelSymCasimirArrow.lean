import CombUnipotent.Theory.SiegelSymCasimirJump

/-! # Passage between highest lines across every open wall -/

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

open Proj

theorem detect' {U : Submodule ℂ (Poly (Slot (Fin n)))} (hu : Stable U)
    (h : Model p x) (hq : q ∈ U) (hs : q ∈ space n) (hn : pairing p q ≠ 0) :
    p ∈ U := by
  have ht : Stable (U ⊓ space n) :=
    fun r t _ hw ↦ ⟨hu r t _ hw.1,stable n r t _ hw.2⟩
  exact (detect ht (fun _ hw ↦ hw.2) h ⟨hq,hs⟩ hn).1

def Arrow (b : ℤ) (x y : Fin n → ℤ) (i : Fin n) :=
  ∃ a p q, Model p (liftWeight x a) ∧ Model q (liftWeight y a) ∧
    ∀ U : Submodule ℂ (Poly (Slot (Fin n))), Stable U →
      direction b a i p ∈ U → q ∈ U

theorem arrow {b : ℤ} {i : Fin n} (h : Adjacent x y i)
    (he : 2*x i + b - i.val ≠ 0) : Arrow b x y i := by
  obtain ⟨a,p,q,hp,hq,hn⟩ := adjacent_pair h
  refine ⟨a,p,q,hp,hq,fun U hu ht ↦ detect' hu hq ?_ (jump_mem b a i hp.sym) ?_⟩
  · rw [formula _ _ _ hp.sym]
    exact U.smul_mem _ ht
  rw [pair_jump h hp hq,edge,entry_diag,mul_comm (X _),← Fischer.adjoint]
  have hc : 2*(x i:ℂ) + b - i.val ≠ 0 := by exact_mod_cast he
  refine mul_ne_zero (mul_ne_zero (by norm_num) hc) (fun h₀ ↦ ?_)
  change pairing (pderiv (diagonal i) q) p = 0 at h₀
  rw [h₀,Complex.zero_re] at hn
  exact lt_irrefl _ hn

end BMSZ.Theory.SiegelSymCasimir
