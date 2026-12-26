import CombUnipotent.Specht.TypeACell

/-! # Row stabilizers force the dominance inequalities of Young’s rule -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

variable {n m : ℕ} {P Q R T : YoungDiagram}
open Labels

def top (P : YoungDiagram) (k : ℕ) : ℤ := ∑ i ∈ range k, (P.rowLen i : ℤ)

theorem top_eq (t : Tableau n P) (k : ℕ) :
    top P k = ∑ i, if (t i).val.1 < k then (1 : ℤ) else 0 := by
  simp_rw [top,rowLen_eq_count t,← sum_boole]
  rw [sum_comm]
  simp

theorem top_ext (h : ∀ k, top P k = top Q k) : P = Q := by
  apply Pieri.rows_ext
  intro k
  have he := h (k + 1)
  simp only [top,sum_range_succ] at he
  have he' := h k
  unfold top at he'
  omega

/-- In each column of Q of height h, at most min(k,h) entries
can come from the top k rows of P. The second indicator removes
the common contribution of the columns of height less than k. -/
theorem top_le (t : Tableau n P) (u : Tableau n Q)
    (g : Perm (Fin n)) (hi : Function.Injective fun i ↦ ((u (g i)).val.2,(t i).val.1))
    (k : ℕ) : top P k ≤ top Q k := by
  let f : Fin n → ℕ × ℕ := fun i ↦ ((t i).val.1,(u (g i)).val.2)
  let w : ℕ × ℕ → ℤ := fun c ↦
    (if c.1 < k then 1 else 0) - (if Q.colLen c.2 < k then 1 else 0)
  have hc := finset_signed_sum_le (univ.image f) Q.cells w
    (fun c hc ↦ by
      have := YoungDiagram.mem_iff_lt_colLen.mp hc
      dsimp [w]; split_ifs <;> omega)
    (fun c hc ↦ by
      have : ¬ c.1 < Q.colLen c.2 := fun h ↦ hc (YoungDiagram.mem_iff_lt_colLen.mpr h)
      dsimp [w]; split_ifs <;> omega)
  have hf : Function.Injective f := fun _ _ he ↦ hi (congrArg Prod.swap he)
  rw [sum_image hf.injOn,← tableau_sum u w] at hc
  simp only [f,w,sum_sub_distrib] at hc
  rw [Equiv.sum_comp g (fun i ↦ (if Q.colLen (u i).val.2 < k then (1 : ℤ) else 0))] at hc
  rw [top_eq t,top_eq u]
  exact (sub_le_sub_iff_right _).mp hc

theorem dominates (t : Tableau n P) (u : Tableau n Q) (h : rowMult t u ≠ 0) (k : ℕ) :
    top P k ≤ top Q k := by
  rw [after_sign] at h
  obtain ⟨g,hg⟩ := col_transversal _ _ (Nat.pos_of_ne_zero h)
  exact top_le t u g hg k

/-- In type A the Lusztig–Spaltenstein image has row lengths Rᵢ + Tᵢ. -/
def Below (P Q R T : YoungDiagram) : Prop :=
  ∀ k, top R k + top T k ≤ top P k + top Q k

theorem only_pair (s : Tableau n P) (t : Tableau m Q)
    (u : Tableau n R) (v : Tableau m T) (ha : Below P Q R T)
    (hn : pairRow s t u v ≠ 0) : R = P ∧ T = Q := by
  rw [pairRow_eq] at hn
  have he (k : ℕ) : top R k = top P k ∧ top T k = top Q k := by
    have := ha k
    have h₁ := dominates s u (left_ne_zero_of_mul hn) k
    have h₂ := dominates t v (right_ne_zero_of_mul hn) k
    omega
  exact ⟨top_ext fun k ↦ (he k).1,top_ext fun k ↦ (he k).2⟩

theorem restrict_eq_truncated (s : Tableau n P) (t : Tableau m Q)
    (u : Tableau n R) (v : Tableau m T) :
    (if Below P Q R T then pairRow s t u v else 0) = truncated s t u v := by
  rw [eq_7_7_label]
  by_cases h : R = P ∧ T = Q
  · obtain ⟨rfl,rfl⟩ := h
    simp [Below,pairRow_eq,row_one]
  rw [ite_eq_right h]
  split
  · next ha => exact by_contra (h ∘ only_pair s t u v ha)
  rfl

end BMSZ.Counting.Symmetric
