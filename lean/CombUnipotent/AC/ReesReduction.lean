import CombUnipotent.AC.ReesMonomials
import CombUnipotent.AC.ReesConstant
import CombUnipotent.AC.ReesPieces
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Reduction modulo the Rees parameter in every degree -/

noncomputable section

namespace BMSZ.AC.Saturation.Rees
open Polynomial
open scoped Classical

variable {k R : Type} [Field k] [Ring R] [Algebra k R]
  (F : ℕ → Submodule k R) [SetLike.GradedMonoid F]

variable (h : Monotone F)

/-- Special fibre as the actual quotient ring, before commutativity. -/
abbrev Reduction := (ring F) ⧸ (parameter F h).power 1

def quotient : ring F →ₐ[k] Reduction F h := Ideal.Quotient.mkₐ k _

theorem quotient_onto : Function.Surjective (quotient F h) :=
  Ideal.Quotient.mkₐ_surjective _ _

theorem quotient_zero (p : ring F) :
    quotient F h p = 0 ↔ p ∈ (parameter F h).power 1 :=
  Ideal.Quotient.eq_zero_iff_mem

theorem quotient_coeff (p : ring F) :
    quotient F h p = 0 ↔ p.val.coeff 0 = 0 ∧ ∀ i, p.val.coeff (i+1) ∈ F i :=
  (quotient_zero F h p).trans (in_parameter F h p)

def termMap (n : ℕ) : F n →ₗ[k] ring F where
  toFun := term F n
  map_add' x y := Subtype.ext (map_add (monomial n) x.val y.val)
  map_smul' c x := Subtype.ext (smul_monomial c n x.val).symm

def symbol (n : ℕ) : F n →ₗ[k] Reduction F h :=
  (quotient F h).toLinearMap.comp (termMap F n)

theorem symbol_apply (n : ℕ) (x : F n) : symbol F h n x = quotient F h (term F n x) := rfl

theorem symbol_degree_zero (x : F 0) :
    symbol F h 0 x = 0 ↔ x.val = 0 :=
  (quotient_zero F h _).trans (term_zero F h x)

theorem symbol_succ (n : ℕ) (x : F (n+1)) :
    symbol F h (n+1) x = 0 ↔ x.val ∈ F n :=
  (quotient_zero F h _).trans (term_succ F h n x)

theorem symbol_scalar (c : k) (hc : algebraMap k R c ∈ F 0) :
    symbol F h 0 ⟨algebraMap k R c,hc⟩ = algebraMap k (Reduction F h) c := by
  rw [symbol_apply,term_scalar,(quotient F h).commutes]

theorem symbol_one : symbol F h 0 ⟨1,SetLike.one_mem_graded F⟩ = 1 := by
  simpa only [map_one] using symbol_scalar F h (1 : k)
    (by rw [map_one]; exact SetLike.one_mem_graded F)

theorem symbol_parameter :
    symbol F h 1 ⟨1,h (Nat.zero_le 1) (SetLike.one_mem_graded F)⟩ = 0 :=
  (symbol_succ F h 0 _).mpr (SetLike.one_mem_graded F)

theorem symbol_product (m n : ℕ) (x : F m) (y : F n) :
    symbol F h m x * symbol F h n y =
      symbol F h (m+n) ⟨x.val * y.val,SetLike.mul_mem_graded x.prop y.prop⟩ := by
  rw [symbol_apply,symbol_apply,symbol_apply,← map_mul,term_product]

end BMSZ.AC.Saturation.Rees
