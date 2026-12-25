import CombUnipotent.MYD.BDImage

/-! # Quasi-distinguished dual partitions and primitive selection bits -/

namespace PPSet
variable {w v : PPSet} {γ : RootType}

/-- Prepend one bit before the surviving primitive indices. -/
def prepend (w : PPSet) (e : Fin 2) : PPSet :=
  if e = 1 then insert 0 (w.image (·+1)) else w.image (·+1)

@[simp] theorem zero_prepend (w : PPSet) (e : Fin 2) : 0 ∈ w.prepend e ↔ e = 1 := by
  fin_cases e <;> simp [prepend]

@[simp] theorem succ_prepend (w : PPSet) (e : Fin 2) (i : ℕ) :
    i+1 ∈ w.prepend e ↔ i ∈ w := by
  unfold prepend
  split <;> simp

@[simp] theorem epsilon_prepend (w : PPSet) (e : Fin 2) : (w.prepend e).epsilon = e := by
  fin_cases e <;> simp [epsilon]

@[simp] theorem descend_prepend (w : PPSet) (e : Fin 2) : (w.prepend e).descendCM = w := by
  ext i; rw [mem_descendCM,succ_prepend]

theorem prepend_descend (w : PPSet) : w.descendCM.prepend w.epsilon = w := by
  ext i
  cases i with
  | zero => simp [epsilon]
  | succ i => rw [succ_prepend,mem_descendCM]

theorem recover (he : w.epsilon = v.epsilon) (hd : w.descendCM = v.descendCM) : w = v := by
  calc
    w = w.descendCM.prepend w.epsilon := w.prepend_descend.symm
    _ = v.descendCM.prepend v.epsilon := by rw [he,hd]
    _ = v := v.prepend_descend

theorem descend_orthogonal (ho : PBP.IsB γ ∨ γ = .D) (w : PPSet) : w.descend γ = w := by
  rcases ho with (rfl|rfl)|rfl <;> rfl

theorem descend_symplectic (hm : γ = .C ∨ γ = .M) (w : PPSet) : w.descend γ = w.descendCM := by
  rcases hm with rfl|rfl <;> rfl

end PPSet

namespace DualPart
open BMSZ.Orbit
variable {dp : DualPart} {x y : ℕ} {γ δ : RootType} {w : PPSet} {e : Fin 2} {b : Bool}

/-- Definition 4.8 with the one-based consecutive pairs of Definition 3.5. -/
def Quasi (dp : DualPart) (γ : RootType) : Prop :=
  ∀ k, row dp (γ.pairStart k) = row dp (γ.pairStart k + 1) → row dp (γ.pairStart k) = 0

theorem Quasi.of_ordinary (hq : Quasi dp γ) (he : ordinary γ = ordinary δ) : Quasi dp δ := by
  have h : γ.pairStart = δ.pairStart := by
    cases γ <;> cases δ <;> first | rfl | simp [ordinary] at he
  intro k; rw [← h]; exact hq k

theorem Quasi.tail (hq : Quasi (x :: dp) γ) (h : OrbitInput (x :: dp) γ)
    (hl : γ.IsLiftFrom δ) : Quasi dp δ := by
  intro k
  have hp : 0 < δ.pairStart k := by cases δ <;> simp [RootType.pairStart]
  have h₁ := row_tail (x :: dp) hp
  have h₂ := row_tail (x :: dp) (Nat.succ_pos _)
    (i := δ.pairStart k + 1)
  rw [h.regular,List.tail_cons] at h₁ h₂
  rw [h₁,h₂]
  obtain ⟨i,hi⟩ : ∃ i, δ.pairStart k + 1 = γ.pairStart i := by
    rcases hl with rfl|rfl
    · cases γ <;> simp only [RootType.pairStart,RootType.dualDescent] <;>
        first | exact ⟨k,by omega⟩ | exact ⟨k+1,by omega⟩
    · cases δ <;> simp only [RootType.pairStart,RootType.dualDescent] <;>
        first | exact ⟨k,by omega⟩ | exact ⟨k+1,by omega⟩
  rw [hi]
  exact hq i

theorem Quasi.strict (hq : Quasi (x :: dp) γ) (h : OrbitInput (x :: dp) γ)
    (hm : γ = .C ∨ γ = .M) : first dp < x := by
  have hp : γ.pairStart 0 = 1 := by rcases hm with rfl|rfl <;> rfl
  have hh := hq 0
  rw [hp,show row (x :: dp) 1 = x by rw [row,h.regular]; rfl,
    show row (x :: dp) (1+1) = first dp by rw [row,h.regular]; cases dp <;> rfl] at hh
  cases dp with
  | nil => exact h.head_pos
  | cons y dp =>
    have hle := h.head_ge
    have hp := h.head_pos
    simp only [first_cons] at hh ⊢
    omega

theorem Quasi.rest (hq : Quasi (x :: y :: dp) (bdLabel b))
    (h : OrbitInput (x :: y :: dp) (bdLabel b)) : Quasi dp (bdLabel b) :=
  (hq.tail h (.inl rfl)).tail h.tail (.inr rfl)

theorem Quasi.strict_bd (hq : Quasi (x :: y :: dp) (bdLabel b))
    (h : OrbitInput (x :: y :: dp) (bdLabel b)) : first dp < y :=
  (hq.tail h (.inl rfl)).strict h.tail (by cases b <;> decide)

theorem Quasi.cols (hq : Quasi (x :: dp) γ) (h : OrbitInput (x :: dp) γ)
    (hl : γ.IsLiftFrom δ) : bvCols dp δ = (bvCols (x :: dp) γ).tail := by
  have he : bvExtra (x :: dp) γ = 0 := by
    by_cases hm : γ = .C ∨ γ = .M
    · rw [cm_extra h hm,ite_eq_right (hq.strict h hm).ne']
    · cases γ <;> first | rfl | simp at hm
  have hh := bvCols_descent h
  rw [show orbitDescent (x :: dp) γ = dp by cases γ <;> rfl,he,addFirst_zero] at hh
  rw [(descent_labels hl).2.1,hh]

theorem selections_of_ordinary (he : ordinary γ = ordinary δ) (dp : DualPart) :
    selections dp γ = selections dp δ := by
  have hp : γ.pairStart = δ.pairStart := by
    cases γ <;> cases δ <;> first | rfl | simp [ordinary] at he
  simp only [selections,primitivePairs,hp]

theorem selections_empty (γ : RootType) : selections [] γ = {∅} := by
  simp [selections,primitivePairs,regular]

theorem selections_bd (h : OrbitInput (x :: dp) γ) (ho : PBP.IsB γ ∨ γ = .D)
    (hl : γ.IsLiftFrom δ) : selections (x :: dp) γ = selections dp δ := by
  have he := selections_descend (x :: dp) hl
  simpa only [PPSet.descend_orthogonal ho,Finset.image_id',h.regular,List.tail_cons] using he

theorem selection_cm (h : OrbitInput (x :: dp) γ) (hm : γ = .C ∨ γ = .M)
    (hl : γ.IsLiftFrom δ) :
    w.prepend e ∈ selections (x :: dp) γ ↔
      w ∈ selections dp δ ∧ (e = 1 → 0 ∈ primitivePairs (x :: dp) γ) := by
  have he := primitivePairs_descend (x :: dp) hl
  rw [h.regular,List.tail_cons,PPSet.descend_symplectic hm] at he
  rw [selections,selections,Finset.mem_powerset,Finset.mem_powerset,← he]
  constructor
  · intro hh
    exact ⟨fun k hk ↦ (PPSet.mem_descendCM _ _).mpr
      (hh ((PPSet.succ_prepend w e k).mpr hk)),fun ha ↦ hh ((w.zero_prepend e).mpr ha)⟩
  · rintro ⟨hh,ha⟩ (_|k) hk
    · exact ha ((w.zero_prepend e).mp hk)
    · exact (PPSet.mem_descendCM _ _).mp (hh ((w.succ_prepend e k).mp hk))

theorem primitive_zero_cm (h : OrbitInput (x :: dp) γ) (hm : γ = .C ∨ γ = .M) :
    0 ∈ primitivePairs (x :: dp) γ ↔ first dp < x ∧ (γ = .M ∨ dp ≠ []) := by
  have hp : γ.pairStart 0 = 1 := by rcases hm with rfl|rfl <;> rfl
  have hg : oddRows γ = false ↔ γ = .M := by rcases hm with rfl|rfl <;> decide
  have hd : 0 < first dp ↔ dp ≠ [] := by
    cases dp with
    | nil => simp
    | cons _ _ => simp [h.tail.head_pos]
  rw [mem_primitivePairs_of_goodParity h.parity,hp,
    show row (x :: dp) 1 = x by rw [row,h.regular]; rfl,
    show row (x :: dp) (1+1) = first dp by rw [row,h.regular]; cases dp <;> rfl,hg,hd]

theorem selections_tailed (h : OrbitInput [x] .C) : selections [x] .C = {∅} := by
  have hp : primitivePairs [x] .C = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    cases i with
    | zero => simpa using (primitive_zero_cm h (.inl rfl)).mp hi
    | succ i =>
      have he := primitivePairs_descend [x] (show RootType.C.IsLiftFrom .D from .inl rfl)
      rw [h.regular,List.tail_cons,PPSet.descend_symplectic (.inl rfl)] at he
      have := (PPSet.mem_descendCM _ i).mpr hi
      rw [he] at this
      simp [primitivePairs,regular] at this
  simp [selections,hp]

end DualPart
