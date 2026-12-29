import CombUnipotent.Howe.TraceExpansion

/-!
# Products of ordered equations

Under multiplication the lists concatenate in reverse order.
Only the pairs of terms of full length contribute to the symbol.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Finset
open scoped Classical

variable {ι A : Type} [Ring A] [Algebra ℂ A] {D : ι → A}
  {T U : A} {p q : (ι → ℂ) → ℂ} {m n : ℕ}

theorem Expansion.mul (h : Expansion D m T p) (h' : Expansion D n U q) :
    Expansion D (m+n) (T*U) (p*q) := by
  obtain ⟨I,d,w,k,hw,hk,hp⟩ := h
  obtain ⟨J,e,v,l,hv,hl,hq⟩ := h'
  refine ⟨I × J,inferInstance,fun z ↦ v z.2 ++ w z.1,fun z ↦ k z.1 * l z.2,?_,?_,fun ξ ↦ ?_⟩
  · rintro ⟨i,j⟩
    simp only [List.length_append]
    exact (Nat.add_le_add (hv j) (hw i)).trans_eq (Nat.add_comm ..)
  · rw [hk,hl,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [eval_append,smul_mul_assoc,mul_smul_comm,smul_smul]
  rw [Pi.mul_apply,hp,hq,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have hlen : (v j).length + (w i).length = m+n ↔
      (w i).length = m ∧ (v j).length = n := by
    have := hw i
    have := hv j
    omega
  simp only [List.length_append,hlen,eval_append]
  by_cases hi : (w i).length = m
  · by_cases hj : (v j).length = n
    · simp only [hi,hj,ite_true,true_and]
      ring
    simp [hj]
  simp [hi]

theorem Expansion.pow (h : Expansion D m T p) (j : ℕ) :
    Expansion D (m*j) (T^j) (p^j) := by
  induction j with
  | zero => simpa using Expansion.one D
  | succ j ih =>
    rw [Nat.mul_succ,pow_succ,pow_succ]
    exact ih.mul h

open Polynomial in
theorem Expansion.monic (h : Expansion D m T p) (hm : 0 < m)
    {P : ℂ[X]} (hp : P.Monic) :
    Expansion D (m*P.natDegree) (aeval T P) (p^P.natDegree) := by
  let f (j : ℕ) : (ι → ℂ) → ℂ :=
    if j = P.natDegree then fun ξ ↦ P.coeff j * (p ^ j) ξ else 0
  have he : p ^ P.natDegree = ∑ j ∈ Finset.range (P.natDegree+1), f j := by
    rw [sum_eq_single P.natDegree]
    · ext ξ
      simp [f,hp.coeff_natDegree]
    · exact fun i _ hi ↦ ite_eq_right hi
    simp
  rw [he,aeval_eq_sum_range]
  apply Expansion.sum
  intro i hi
  rw [mem_range] at hi
  by_cases e : i = P.natDegree
  · simp only [f,e,ite_true]
    exact (h.pow _).smul _
  simp only [f,ite_eq_right e]
  exact ((h.pow i).smul _).weaken (Nat.mul_lt_mul_of_pos_left (by omega) hm)

end BMSZ.Howe.Scale
