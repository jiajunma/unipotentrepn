import CombUnipotent.CountingProof.Quaternionic

/-!
# Uniqueness of quaternionic naive descent

In [BMSZb] Lemmas 10.4 and 10.5, every left cell carries a dot or an s.
On the right the only other symbol is r. Thus the cell conditions are exactly
preservation of the r positions in the surviving right columns. These conditions
determine the new painting even without the separation used for the bijection.
-/

namespace Quaternionic

variable {n m : ℕ} {a b : Fin n → ℕ}

/-- The r strip of a C* right column starts at the second cut. -/
theorem CStar.right_r_iff (τ : CStar a b) (i : Fin n) (j : ℕ) :
    τ.rightSymbol i j = .r ↔ τ.t i ≤ j := by
  have := τ.lo i
  unfold rightSymbol
  split_ifs <;> simp <;> omega

/-- The r strip of a D* right column starts immediately after the common dots. -/
theorem DStar.right_r_iff (τ : DStar m a b) (i : Fin n) (j : ℕ) :
    τ.symbol .R i j = .r ↔ τ.t i ≤ j := by
  simp [symbol]

/-- Two different cuts are distinguished at the smaller cut, inside the column. -/
private theorem cut_eq_iff {x y h : ℕ} (hx : x ≤ h) (hy : y ≤ h) :
    x = y ↔ ∀ j < h, (x ≤ j ↔ y ≤ j) := by
  constructor
  · rintro rfl _ _
    exact Iff.rfl
  · intro e
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact (hxy.not_ge ((e x (hxy.trans_le hy)).mp le_rfl)).elim
    · exact hxy
    · exact (hxy.not_ge ((e y (hxy.trans_le hx)).mpr le_rfl)).elim

/-- The adjacent left bound and the right strip imply the full s strip after descent. -/
theorem DStar.later_cut (τ : DStar m a b) (i j : Fin n) (hij : i < j) : τ.t j ≤ a i := by
  let k : Fin n := ⟨i.val + 1, by omega⟩
  have hk : leftD m a k = a i := by
    change Fin.cons (α := fun _ ↦ ℕ) m a i.succ = a i
    rw [Fin.cons_succ]
  refine le_trans ?_ ((τ.left k).trans_eq hk)
  have hkj : k ≤ j := hij
  rcases lt_or_eq_of_le hkj with h | h
  · exact (τ.right j).trans (τ.r_strip k j h)
  · rw [h]

/-- Drop the first left column of any D* painting. -/
def DStar.naive (τ : DStar m a b) : CStar a b :=
  ⟨τ.t, τ.s_strip, τ.right, τ.later_cut, τ.r_strip⟩

/-- The cell rule in Lemma 10.5 recovers the entire target, including empty strips. -/
theorem DStar.naive_iff (τ : DStar m a b) (σ : CStar a b) :
    σ = τ.naive ↔ ∀ i, ∀ j < b i, (σ.rightSymbol i j = .r ↔ τ.symbol .R i j = .r) := by
  simp only [CStar.right_r_iff, DStar.right_r_iff]
  constructor
  · rintro rfl _ _ _
    exact Iff.rfl
  · intro h
    exact CStar.ext (funext fun i ↦ (cut_eq_iff (σ.hi i) (τ.right i)).mpr (h i))

/-- Counting, Lemma 10.5 for D*. -/
theorem lemma_10_5_DStar (τ : DStar m a b) :
    ∃! σ : CStar a b, ∀ i, ∀ j < b i, (σ.rightSymbol i j = .r ↔ τ.symbol .R i j = .r) :=
  ⟨τ.naive, (τ.naive_iff _).mp rfl, fun σ ↦ (τ.naive_iff σ).mpr⟩

/-- The forward map of the D* bijection is the unique naive descent. -/
theorem descentD_iff (hs : Separated a b) (hl : ∀ i, b i ≤ leftD m a i)
    (τ : DStar m a b) (σ : CStar a b) :
    σ = descentD hs hl τ ↔ ∀ i, ∀ j < b i, (σ.rightSymbol i j = .r ↔ τ.symbol .R i j = .r) :=
  τ.naive_iff σ

/-- With no columns there is one empty D* painting and it descends back to the input. -/
theorem lemma_10_4_CStar_empty {a b : Fin 0 → ℕ} (τ : CStar a b) :
    ∃! σ : DStar 0 a b, σ.naive = τ := by
  let σ : DStar 0 a b := ⟨a, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  exact ⟨σ, CStar.ext (funext fun i ↦ Fin.elim0 i),
    fun _ _ ↦ DStar.ext (funext fun i ↦ Fin.elim0 i)⟩

section FirstColumn

variable {a b : Fin (n + 1) → ℕ}

/-- Drop the first right column of any C* painting using its s strip. -/
def CStar.naive (τ : CStar a b) : DStar (a 0) (drop a) (drop b) where
  t := drop τ.t
  left i := by
    have he : Fin.cons (α := fun _ ↦ ℕ) (a 0) (drop a) = a := Fin.cons_self_tail a
    rw [leftD, he]
    exact τ.s_strip _ _ Fin.castSucc_lt_succ
  right i := τ.hi i.succ
  s_strip i := τ.lo i.succ
  r_strip i j hij := τ.r_strip i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)

/-- The cell rule in Lemma 10.4 determines the new common dot heights. -/
theorem CStar.naive_iff (τ : CStar a b) (σ : DStar (a 0) (drop a) (drop b)) :
    σ = τ.naive ↔ ∀ i, ∀ j < b i.succ, (σ.symbol .R i j = .r ↔ τ.rightSymbol i.succ j = .r) := by
  simp only [CStar.right_r_iff, DStar.right_r_iff]
  constructor
  · rintro rfl _ _ _
    exact Iff.rfl
  · intro h
    exact DStar.ext (funext fun i ↦ (cut_eq_iff (σ.right i) (τ.hi i.succ)).mpr (h i))

/-- Counting, Lemma 10.4 for C*, including deletion of the only right column. -/
theorem lemma_10_4_CStar (τ : CStar a b) :
    ∃! σ : DStar (a 0) (drop a) (drop b),
      ∀ i, ∀ j < b i.succ, (σ.symbol .R i j = .r ↔ τ.rightSymbol i.succ j = .r) :=
  ⟨τ.naive, (τ.naive_iff _).mp rfl, fun σ ↦ (τ.naive_iff σ).mpr⟩

/-- The C* map on separated heights is the unique naive descent. -/
theorem descentC_iff (hs : Separated a b) (τ : CStar a b)
    (σ : DStar (a 0) (drop a) (drop b)) :
    σ = descentC hs τ ↔
      ∀ i, ∀ j < b i.succ, (σ.symbol .R i j = .r ↔ τ.rightSymbol i.succ j = .r) :=
  τ.naive_iff σ

end FirstColumn
end Quaternionic
