import CombUnipotent.CountingProof.OddExchange

/-! # Applying a local odd-pair move to the shapes in (8.9) -/

namespace DualPart.OddSwap

variable {dp : DualPart} {γ : RootType} {w : PPSet} {k : ℕ}

theorem Exchange.of_columns {p q p' q' : ℕ → ℕ} {X Y : ℕ}
    (hp : Antitone p') (hq : Antitone q) (hq' : Antitone q') (h : Fixed p q p' q' k)
    (hlt : Y < X) (h₁ : p (k+1) = X+1) (h₂ : q k = Y)
    (h₃ : p' (k+1) = Y+1) (h₄ : q' k = X) : Exchange p q p' q' k X Y where
  toFixed := h
  lt := hlt
  srcP := h₁
  srcQ := h₂
  dstP := h₃
  dstQ := h₄
  prev j hj := by
    rw [← h₄,← h.right j (by omega)]
    exact hq' (by omega)
  afterP := by
    rw [← h₃,← h.left (k+2) (by omega)]
    exact hp (by omega)
  afterQ := by rw [← h₂]; exact hq (Nat.le_succ _)

def high (dp : DualPart) (γ : RootType) (k : ℕ) := (row dp (γ.pairStart k) - 1) / 2
def low (dp : DualPart) (γ : RootType) (k : ℕ) := (row dp (γ.pairStart k + 1) - 1) / 2

theorem at_pair (ho : oddRows γ = true) (hg : GoodParity dp γ)
    (hw : w ∈ selections dp γ) (hk : k ∈ w) :
    low dp γ k < high dp γ k ∧
    (shapes dp γ w).1.colLen (leftSlot γ k) = high dp γ k + 1 ∧
    (shapes dp γ w).2.colLen (rightSlot γ k) = low dp γ k ∧
    (shapes dp γ (w.erase k)).1.colLen (leftSlot γ k) = low dp γ k + 1 ∧
    (shapes dp γ (w.erase k)).2.colLen (rightSlot γ k) = high dp γ k := by
  have h := Finset.mem_powerset.mp hw hk
  have h₀ := (mem_primitivePairs dp γ k).mp h
  have h₁ := (mem_primitivePairs_of_goodParity hg k).mp h
  have h₂ := shapes_pair dp γ w k
  have h₃ := shapes_pair dp γ (w.erase k) k
  simp [pairHeights,ho,hk] at h₁ h₂ h₃
  unfold high low
  omega

theorem away (dp : DualPart) (γ : RootType) (w : PPSet) {j : ℕ} (hj : j ≠ k) :
    (shapes dp γ (w.erase k)).1.colLen (leftSlot γ j) =
      (shapes dp γ w).1.colLen (leftSlot γ j) ∧
    (shapes dp γ (w.erase k)).2.colLen (rightSlot γ j) =
      (shapes dp γ w).2.colLen (rightSlot γ j) :=
  shapes_pair_congr dp γ (by simp [hj])

theorem cols_anti (P : YoungDiagram) : Antitone P.colLen :=
  fun _ _ h ↦ P.colLen_anti _ _ h

theorem exchangeD (hg : GoodParity dp .D) (hw : w ∈ selections dp .D) (hk : k ∈ w) :
    Exchange (shapes dp .D w).1.colLen (shapes dp .D w).2.colLen
      (shapes dp .D (w.erase k)).1.colLen (shapes dp .D (w.erase k)).2.colLen
      k (high dp .D k) (low dp .D k) := by
  obtain ⟨hl,h₁,h₂,h₃,h₄⟩ := at_pair rfl hg hw hk
  refine Exchange.of_columns (cols_anti _) (cols_anti _) (cols_anti _)
    ⟨?_,fun _ hj ↦ (away dp .D w hj).2⟩ hl h₁ h₂ h₃ h₄
  rintro (_|j) hj
  · rw [shapes_first_D,shapes_first_D]
  · exact (away dp .D w (k := k) (j := j) (by omega)).1

theorem exchangeC (hg : GoodParity dp .C) (hw : w ∈ selections dp .C) (hk : k+1 ∈ w) :
    Exchange (shapes dp .C w).1.colLen (fun j ↦ (shapes dp .C w).2.colLen (j+1))
      (shapes dp .C (w.erase (k+1))).1.colLen
      (fun j ↦ (shapes dp .C (w.erase (k+1))).2.colLen (j+1))
      k (high dp .C (k+1)) (low dp .C (k+1)) := by
  obtain ⟨hl,h₁,h₂,h₃,h₄⟩ := at_pair rfl hg hw hk
  refine Exchange.of_columns (cols_anti _) (fun _ _ h ↦ cols_anti _ (Nat.succ_le_succ h))
    (fun _ _ h ↦ cols_anti _ (Nat.succ_le_succ h))
    ⟨fun _ hj ↦ (away dp .C w hj).1,?_⟩ hl h₁ h₂ h₃ h₄
  exact fun j hj ↦ (away dp .C w (j := j+1) (k := k+1) (by omega)).2

def eraseD (hg : GoodParity dp .D) (hw : w ∈ selections dp .D) (hk : k ∈ w) :
    Paintings dp .D w ≃ Paintings dp .D (w.erase k) :=
  (exchangeD hg hw hk).equivD

noncomputable def eraseC (hg : GoodParity dp .C) (hw : w ∈ selections dp .C) (hk : k ∈ w) :
    Paintings dp .C w ≃ Paintings dp .C (w.erase k) := by
  cases k with
  | zero => exact (pairShiftC hg hw hk).symm
  | succ j =>
    have he : (shapes dp .C (w.erase (j+1))).2.colLen 0 = (shapes dp .C w).2.colLen 0 :=
      (away dp .C w (j := 0) (k := j+1) (by omega)).2
    apply (exchangeC hg hw hk).equivC he
    intro _
    rw [← he,← (exchangeC hg hw hk).dstQ]
    exact cols_anti _ (Nat.zero_le _)

end DualPart.OddSwap
