import CombUnipotent.CountingProof.QuaternionicInput

/-! # Matching the actual shapes (8.9) and the primitive selections -/

namespace Quaternionic
open DualPart

variable {dp : DualPart} {γ : RootType} {p : Heights} {w : PPSet} {n k : ℕ}

theorem num_pairs (dp : DualPart) : (heights dp).n = (dp.length+1)/2 := by
  induction dp using List.twoStepInduction with
  | nil => rfl
  | singleton => simp [heights,Heights.cons,empty]
  | cons_cons x y dp ih =>
    simp only [heights,Heights.cons,List.length_cons]; omega

theorem pair_entries (h : OrbitInput dp .C) (i : Fin (heights dp).n) :
    dp.getD (2*i.val) 0 = 2*(heights dp).b i + 1 ∧
    dp.getD (2*i.val+1) 0 = 2*(heights dp).a i - 1 := by
  induction dp using List.twoStepInduction with
  | nil => exact Fin.elim0 i
  | singleton x =>
    have hx : x % 2 = 1 := h.head_mod
    revert i
    rw [heights]
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨show x = 2*(x/2)+1 by omega,rfl⟩
    | succ i => exact Fin.elim0 i
  | cons_cons x y dp ih =>
    have hx : x % 2 = 1 := h.head_mod
    have hy : y % 2 = 1 := h.tail.head_mod
    revert i
    rw [heights]
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨show x = 2*(x/2)+1 by omega,show y = 2*((y+1)/2)-1 by omega⟩
    | succ i =>
      rw [Fin.val_succ,show 2*(i.val+1)=2*i.val+2 by omega,
        show 2*i.val+2+1=2*i.val+1+2 by omega]
      exact ih h.tail.tail i

/-- The complete odd pairs and the terminal zero, with one-based row numbering. -/
structure Coordinates (dp : DualPart) (γ : RootType) (p : Heights) : Prop where
  odd : oddRows γ
  ordered : Ordered p.a p.b
  pair : ∀ i : Fin p.n, row dp (γ.pairStart i.val) = 2*p.b i + 1 ∧
    row dp (γ.pairStart i.val+1) = 2*p.a i - 1
  outside : ∀ k, p.n ≤ k → row dp (γ.pairStart k) = 0

theorem coordinates_C (h : OrbitInput dp .C) : Coordinates dp .C (heights dp) := by
  refine ⟨rfl,(input_C h).ordered,?_,?_⟩
  · intro i
    simp only [row,h.regular,RootType.pairStart,Nat.add_sub_cancel]
    exact pair_entries h i
  · intro k hk
    rw [num_pairs] at hk
    simp [row,h.regular,RootType.pairStart,List.getD,
      List.getElem?_eq_none (show dp.length ≤ 2*k by omega)]

theorem coordinates_D (h : OrbitInput dp .D) : Coordinates dp .D (heights dp.tail) := by
  refine ⟨rfl,(input_D h).tail.ordered,?_,?_⟩
  · cases dp with
    | nil => intro i; exact Fin.elim0 i
    | cons x dp =>
      intro i
      have h₁ := row_tail (x::dp) (i := 2*i.val+1) (by omega)
      have h₂ := row_tail (x::dp) (i := 2*i.val+2) (by omega)
      rw [h.regular] at h₁ h₂
      rw [RootType.pairStart,← h₁,← h₂]
      exact (coordinates_C (dp := dp) h.tail).pair i
  · intro k hk
    rw [num_pairs,List.length_tail] at hk
    simp [row,h.regular,RootType.pairStart,List.getD,
      List.getElem?_eq_none (show dp.length ≤ 2*k+1 by omega)]

def bits (n : ℕ) (w : PPSet) : Finset (Fin n) := Finset.univ.filter fun i ↦ i.val ∈ w

@[simp] theorem mem_bits {i : Fin n} : i ∈ bits n w ↔ i.val ∈ w := by simp [bits]

namespace Coordinates

variable (h : Coordinates dp γ p)
include h

/-- The two coordinates are the actual left and right column lengths after
the primitive-pair exchange, including any vanishing columns. -/
theorem shape (w : PPSet) (i : Fin p.n) :
    ((shapes dp γ w).1.colLen (leftSlot γ i.val),
      (shapes dp γ w).2.colLen (rightSlot γ i.val)) =
    (markedA p.a p.b (bits p.n w) i,markedB p.a p.b (bits p.n w) i) := by
  rw [shapes_pair,h.odd,(h.pair i).1,(h.pair i).2]
  by_cases hw : i.val ∈ w <;> simp [pairHeights,markedA,markedB,hw] <;> omega

theorem beyond (w : PPSet) (hk : p.n ≤ k) :
    ((shapes dp γ w).1.colLen (leftSlot γ k),(shapes dp γ w).2.colLen (rightSlot γ k)) = (0,0) := by
  have he : row dp (γ.pairStart k+1) = 0 := Nat.eq_zero_of_le_zero
    ((row_le dp (Nat.le_succ _)).trans_eq (h.outside _ hk))
  rw [shapes_pair,h.odd,h.outside _ hk,he]
  cases decide (k ∈ w) <;> rfl

theorem index_bound (hw : w ∈ selections dp γ) (hk : k ∈ w) : k < p.n := by
  have ha := (Finset.mem_powerset.mp hw) hk
  have hb := (mem_primitivePairs dp γ k).mp ha
  by_contra! hn
  rw [h.outside _ hn] at hb
  exact Nat.not_lt_zero _ hb.1

theorem empty_selection (hw : w ∈ selections dp γ) (he : bits p.n w = ∅) : w = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun k hk ↦ ?_
  have hb : (⟨k,h.index_bound hw hk⟩ : Fin p.n) ∈ bits p.n w := mem_bits.mpr hk
  simp [he] at hb

end Coordinates
end Quaternionic
