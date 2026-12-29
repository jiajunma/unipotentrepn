import CombUnipotent.Annihilator.LeadingWord
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Multiset

/-! # Testing linear independence on a fixed word length -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open Module
open scoped Classical

variable {I J : Type}

open MvPolynomial

theorem eval_counts (x : I → ℂ) (l : List I) :
    eval x (monomial (Multiset.toFinsupp (l : Multiset I)) 1) = (l.map x).prod := by
  induction l with
  | nil =>
    rw [Multiset.coe_nil,map_zero,monomial_zero']
    simp
  | cons i l ih =>
    rw [← Multiset.cons_coe,← Multiset.singleton_add,map_add,Multiset.toFinsupp_singleton,
      monomial_single_add,pow_one,map_mul,eval_X,ih,List.map_cons,List.prod_cons]

theorem separate (w : J → List I) (hi : Function.Injective fun j ↦ (w j : Multiset I))
    (s : Finset J) (g : J → ℂ)
    (h : ∀ x : I → ℂ, ∑ j ∈ s, g j * ((w j).map x).prod = 0) :
    ∀ j ∈ s, g j = 0 := by
  have hu := (basisMonomials I ℂ).linearIndependent.comp
    (fun j ↦ Multiset.toFinsupp (w j : Multiset I)) (Multiset.toFinsupp.injective.comp hi)
  apply (linearIndependent_iff'.mp hu s g)
  apply MvPolynomial.funext
  intro x
  rw [map_sum,map_zero]
  simpa only [Function.comp_apply,coe_basisMonomials,MvPolynomial.smul_eq_C_mul,
    map_mul,eval_C,eval_counts] using h x

end BMSZ.Counting.Continuation.AV.Word
