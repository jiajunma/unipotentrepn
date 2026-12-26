import CombUnipotent.Specht.StripSums

/-! # Specht character expansion at the identity -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Representation Module
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def degree (P : YoungDiagram) := finrank ℂ (Specht (canonicalTableau P rfl))

theorem degree_eq (s : Tableau a P) : degree P = finrank ℂ (Specht s) := by
  have he : P.card = a := by simpa using Fintype.card_congr s.symm
  subst a
  unfold degree Specht
  rw [spechtSub_tableau_independent (canonicalTableau P rfl) s]

theorem degree_pos (P : YoungDiagram) : 0 < degree P := by
  let s := canonicalTableau P rfl
  apply finrank_pos_iff_exists_ne_zero.mpr
  exact ⟨⟨polytabloid s, mem_cyclic _ _⟩,fun he ↦ polytabloid_ne_zero s (congrArg Subtype.val he)⟩

def mult (ρ : Representation ℂ (Perm (Fin n)) V) (P : YoungDiagram) :=
  if h : P.card = n then
    finrank ℂ ((spechtRep (canonicalTableau P h)).IntertwiningMap ρ)
  else 0

omit [FiniteDimensional ℂ V] in
theorem mult_eq (ρ : Representation ℂ (Perm (Fin n)) V) (s : Tableau n P) :
    mult ρ P = finrank ℂ ((spechtRep s).IntertwiningMap ρ) := by
  have h : P.card = n := by simpa using Fintype.card_congr s.symm
  rw [mult,dite_eq_left h]
  unfold spechtRep Specht
  rw [spechtSub_tableau_independent (canonicalTableau P h) s]

theorem mult_dual (ρ : Representation ℂ (Perm (Fin n)) V) (s : Tableau n P) :
    mult ρ P = finrank ℂ (ρ.IntertwiningMap (spechtRep s)) := by
  rw [mult_eq ρ s]
  let : Invertible (Nat.card (Perm (Fin n)) : ℂ) := invertibleOfNonzero (complex_card_ne_zero _)
  apply Nat.cast_injective (R := ℂ)
  rw [← card_inv_mul_sum_char_mul_char_eq_finrank,← card_inv_mul_sum_char_mul_char_eq_finrank]
  congr 1
  apply Fintype.sum_equiv (Equiv.inv _) _ _
  intro g
  simp [mul_comm]

theorem fourier_one (f : classFunctions n) :
    (∑ p : Nat.Partition n,
      charFunctional (spechtCharacter p).val f.val * degree (partitionDiagram p)) = f.val 1 := by
  have h : f ∈ Submodule.span ℂ (Set.range (spechtCharacter (n := n))) := by
    rw [spechtCharacter_span]; trivial
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨p,rfl⟩ := h
    simp_rw [spechtCharacter_orthonormal,ite_mul,one_mul,zero_mul]
    rw [sum_ite_eq,ite_eq_left (mem_univ _),degree_eq (partitionTableau p)]
    exact (char_one _).symm
  | zero => simp
  | add f g _ _ ih jh =>
    simp only [Submodule.coe_add,map_add,add_mul,sum_add_distrib,ih,jh,Pi.add_apply]
  | smul c f _ ih =>
    simp only [Submodule.coe_smul,map_smul,smul_eq_mul,mul_assoc,← mul_sum,ih,Pi.smul_apply]

theorem dimension (ρ : Representation ℂ (Perm (Fin n)) V) :
    (∑ P ∈ level n, mult ρ P * degree P) = finrank ℂ V := by
  let : Invertible (Nat.card (Perm (Fin n)) : ℂ) := invertibleOfNonzero (complex_card_ne_zero _)
  rw [level,sum_image partitionDiagram_injective.injOn]
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum,← char_one ρ]
  refine Eq.trans ?_ (fourier_one ⟨_,char_mem_classFunctions ρ⟩)
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_mul,mult_eq ρ (partitionTableau p),← card_inv_mul_sum_char_mul_char_eq_finrank]
  rfl

variable {ρ : Representation ℂ (Perm (Fin n)) V}
  {A : YoungDiagram → Prop} [DecidablePred A]

omit [FiniteDimensional ℂ V] in
theorem lower_term (h : ∀ P ∈ level n, A P → 0 < mult ρ P) (P) (hp : P ∈ level n) :
    (if A P then degree P else 0) ≤ mult ρ P * degree P := by
  split
  · next ha => exact Nat.le_mul_of_pos_left _ (h P hp ha)
  · exact Nat.zero_le _

theorem lower_dim (h : ∀ P ∈ level n, A P → 0 < mult ρ P) :
    (∑ P ∈ (level n).filter A, degree P) ≤ finrank ℂ V := by
  rw [sum_filter,← dimension ρ]
  exact sum_le_sum (lower_term h)

theorem sharp_mult (h : ∀ P ∈ level n, A P → 0 < mult ρ P)
    (hu : finrank ℂ V ≤ ∑ P ∈ (level n).filter A, degree P)
    (hp : P.card = n) : mult ρ P = if A P then 1 else 0 := by
  have he := le_antisymm (lower_dim h) hu
  rw [sum_filter,← dimension ρ] at he
  have ht := (sum_eq_sum_iff_of_le (lower_term h)).mp he P (mem_level.mpr hp)
  apply Nat.eq_of_mul_eq_mul_right (degree_pos P)
  rw [← ht,ite_mul,one_mul,zero_mul]

end BMSZ.Counting.Pieri
