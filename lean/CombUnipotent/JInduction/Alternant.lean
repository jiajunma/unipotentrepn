import CombUnipotent.JInduction.Exponents

/-! # The Vandermonde line in the first signed column degree -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

variable {n d : ℕ} {s : Bool} {a : Mon (Fin n) d} {f : Forms (Fin n) d}

def standardMon (s : Bool) (n : ℕ) : Mon (Fin n) (cost s n) :=
  ⟨pattern s 1, pattern_weight _ _⟩

def alternant (s : Bool) (n : ℕ) : Forms (Fin n) (cost s n) :=
  fun a ↦ ∑ p : Perm (Fin n), if a.val = pattern s p then signC p else 0

theorem coeff_one (s : Bool) (n : ℕ) : alternant s n (standardMon s n) = 1 := by
  unfold alternant
  rw [sum_eq_single_of_mem 1 (mem_univ _)]
  · exact (ite_eq_left (show (standardMon s n).val = pattern s 1 from rfl)).trans (map_one signC)
  · intro p _ hn
    exact ite_eq_right fun he ↦ hn ((pattern_injective s he).symm)

theorem phase_pattern (g : SignedPerm (Fin n)) (p : Perm (Fin n))
    (ha : a.val = pattern s p) : phaseAt g a = power s g := by
  have hi (i : Fin n) : g.ε i ^ (a.val (g.π i)) = g.ε i ^ s.toNat := by
    rw [ha, pattern, pow_add, pow_mul, pow_two, g.sq, one_pow, one_mul]
  simp only [phaseAt, hi]
  cases s <;> simp [parity_apply]

theorem pull_pattern (a : Mon (Fin n) d) (s : Bool) (p q : Perm (Fin n)) :
    (pull a q).val = pattern s (p*q) ↔ a.val = pattern s p := by
  change a.val ∘ q = (pattern s p) ∘ q ↔ _
  exact ⟨fun h ↦ funext fun i ↦ by obtain ⟨j,rfl⟩ := q.surjective i; exact congrFun h j,
    fun h ↦ congrArg (· ∘ q) h⟩

theorem alt_mem (s : Bool) (n : ℕ) : alternant s n ∈ altSpace s n (cost s n) := by
  intro g
  funext a
  change phaseAt g a * alternant s n (pull a g.π) = Wreath.factor true s g * alternant s n a
  unfold alternant
  rw [column_value, mul_sum, mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight g.π) _ _ fun p ↦ ?_
  simp only [show Equiv.mulRight g.π p = p*g.π from rfl, pull_pattern]
  by_cases h : a.val = pattern s p
  · rw [ite_eq_left h, ite_eq_left h, phase_pattern g p h, map_mul]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero, mul_zero]

theorem span_alternant {f : Forms (Fin n) (cost s n)} (hf : f ∈ altSpace s n (cost s n)) :
    f (standardMon s n) • alternant s n = f := by
  funext a
  by_cases he : ∃ p, a.val = pattern s p
  · obtain ⟨p,hp⟩ := he
    have ha : a = pull (standardMon s n) p := Subtype.ext hp
    rw [ha, Pi.smul_apply, permuted hf, permuted (alt_mem s n), coeff_one, mul_one,
      smul_eq_mul, mul_comm]
  · have hf0 : f a = 0 := by
      by_contra h
      exact he ((column_support hf h).2 le_rfl)
    have ha : alternant s n a = 0 := by
      by_contra h
      exact he ((column_support (alt_mem s n) h).2 le_rfl)
    rw [Pi.smul_apply, ha, smul_zero, hf0]

theorem first_alt (s : Bool) (n : ℕ) : finrank ℂ (altSpace s n (cost s n)) = 1 := by
  let v : altSpace s n (cost s n) := ⟨alternant s n, alt_mem s n⟩
  have hn : v ≠ 0 := by
    intro he
    have hz : alternant s n (standardMon s n) = 0 :=
      congrArg (fun w : altSpace s n (cost s n) ↦ w.val (standardMon s n)) he
    exact one_ne_zero ((coeff_one s n).symm.trans hz)
  exact (finrank_eq_one_iff_of_ne_zero' _ hn).mpr fun w ↦
    ⟨w.val (standardMon s n), Subtype.ext (span_alternant w.prop)⟩

theorem lower_alt (hd : d < cost s n) : finrank ℂ (altSpace s n d) = 0 := by
  have hz (v : altSpace s n d) : v = 0 := by
    refine Subtype.ext (funext fun a ↦ ?_)
    by_contra h
    exact hd.not_ge (column_support v.prop (a := a) h).1
  have : Subsingleton (altSpace s n d) := ⟨fun v w ↦ (hz v).trans (hz w).symm⟩
  exact finrank_zero_of_subsingleton

end BMSZ.Counting.JInduction
