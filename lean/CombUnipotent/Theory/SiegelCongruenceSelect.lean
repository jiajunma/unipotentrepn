import CombUnipotent.Theory.SiegelCongruenceSpace

/-! # Selecting a joint diagonal weight -/

noncomputable section

namespace BMSZ.Theory.SiegelCongruence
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

variable {n : ℕ}

variable {U : Submodule ℂ (Poly (Slot (Fin n)))} {p : Poly (Slot (Fin n))} {m : Exponents (Fin n)}

def JointWeight (p : Poly (Slot (Fin n))) (m : Exponents (Fin n)) :=
  ∀ i, field (row i i) p = (degree m i : ℂ) • p

theorem select (hu : Proj.Stable U) (hp : p ∈ U) (hm : p.coeff m ≠ 0) :
    ∃ q ∈ U, q.coeff m ≠ 0 ∧ JointWeight q m := by
  let S := {q : Poly (Slot (Fin n)) | q ∈ U ∧ q.coeff m ≠ 0}
  obtain ⟨q,⟨hq,hn⟩,hmin⟩ :=
    (measure (fun q : Poly (Slot (Fin n)) ↦ q.support.card)).wf.has_min S ⟨p,hp,hm⟩
  refine ⟨q,hq,hn,fun i ↦ ?_⟩
  apply MvPolynomial.ext
  intro d
  rw [Skew.degree_coeff,smul_eq_C_mul,coeff_C_mul,mul_comm]
  by_cases h : q.coeff d = 0
  · rw [h,mul_zero,mul_zero]
  suffices ht : degree m i = degree d i by rw [ht]
  by_contra he
  let w := field (row i i) q - (degree d i : ℂ) • q
  have hw (r) : w.coeff r = q.coeff r * ((degree r i : ℂ) - degree d i) := by
    dsimp only [w]
    rw [smul_eq_C_mul]
    simp only [AddMonoidAlgebra.coeff_sub,sub_apply,Skew.degree_coeff,coeff_C_mul]
    ring
  have h₁ : w ∈ U := U.sub_mem (hu i i q hq) (U.smul_mem _ hq)
  have h₂ : w.coeff m ≠ 0 := by
    rw [hw]
    exact mul_ne_zero hn (sub_ne_zero.mpr (by exact_mod_cast he))
  have hs : w.support ⊂ q.support := by
    constructor
    · intro r hr
      have h := mem_support_iff.mp hr
      rw [hw] at h
      exact mem_support_iff.mpr (left_ne_zero_of_mul h)
    intro hl
    have hc := mem_support_iff.mp (hl (mem_support_iff.mpr h))
    rw [hw,sub_self,mul_zero] at hc
    exact hc rfl
  exact hmin w ⟨h₁,h₂⟩ (Finset.card_lt_card hs)

end BMSZ.Theory.SiegelCongruence
