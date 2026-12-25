import CombUnipotent.MYD.Redistribute

/-!
# Existence of naive descent, Lemma 3.7

Construct the two paintings by one uniform operation in the four
directions. The symbol s switches sides, the higher symbols retain
their original side, and both extensions in type B are included.
-/

namespace PBP
namespace Redistribute

variable {U V : PaintedYoungDiagram} {γ δ : RootType} {s : Side} {x : DRCSymbol}

theorem s_allowed : DRCSymbol.s.allowed γ s ↔ descentSide γ = s := by
  cases γ <;> cases s <;> decide

theorem dot_allowed : DRCSymbol.dot.allowed γ s := by
  cases γ <;> cases s <;> decide

theorem pass_symbol (hl : γ.IsLiftFrom δ) (hs : x ≠ .s) :
    x.allowed γ s → x.allowed δ s := by
  rcases hl with rfl|rfl
  · cases γ <;> cases s <;> cases x <;> first | contradiction | decide
  · cases δ <;> cases s <;> cases x <;> first | contradiction | decide

theorem other_side (hl : γ.IsLiftFrom δ) (hs : descentSide γ ≠ s) :
    descentSide δ = s := by
  rcases hl with rfl|rfl
  · cases γ <;> cases s <;> first | contradiction | rfl
  · cases δ <;> cases s <;> first | contradiction | rfl

theorem no_s (hs : descentSide γ ≠ s)
    (hu : ∀ i j, (i,j) ∈ U.shape → (U.paint i j).allowed γ s) (i j : ℕ) :
    U.paint i j ≠ .s := by
  intro he
  have ha := hu i j (U.cell_of_ne_dot (by decide) he)
  rw [he,s_allowed] at ha
  exact hs ha

theorem crop_sym (hl : γ.IsLiftFrom δ) (hm : U.layerMonotone)
    (hu : ∀ i j, (i,j) ∈ U.shape → (U.paint i j).allowed γ s)
    (i j : ℕ) (h : (i,j) ∈ (crop U).shape) : ((crop U).paint i j).allowed δ s := by
  have he := crop_not_s (i := i) (j := j) hm
  apply pass_symbol hl he
  simp only [crop]
  split
  · exact dot_allowed
  · exact hu i _ (YoungDiagram.mem_shiftLeft.mp h)

theorem refill_sym (hl : γ.IsLiftFrom δ) (hs : descentSide γ ≠ s)
    (hm : V.layerMonotone) (U : PaintedYoungDiagram)
    (hv : ∀ i j, (i,j) ∈ V.shape → (V.paint i j).allowed γ s)
    (i j : ℕ) (h : (i,j) ∈ (refill U V hm).shape) :
    ((refill U V hm).paint i j).allowed δ s := by
  simp only [refill]
  split_ifs
  · exact dot_allowed
  · exact s_allowed.mpr (other_side hl hs)
  · exact pass_symbol hl (no_s hs hv i j) (hv i j h)

abbrev OneRow (P Q : PaintedYoungDiagram) (x : DRCSymbol) : Prop :=
  ∀ i s t j k, paintBySide P Q s i j = x → paintBySide P Q t i k = x → s = t ∧ j = k

theorem row_left (h : NoRepeat U x) (hn : ∀ i j, V.paint i j ≠ x) : OneRow U V x := by
  rintro i (_|_) (_|_) j k hj hk
  · exact ⟨rfl,h _ _ _ hj hk⟩
  · exact (hn i k hk).elim
  · exact (hn i j hj).elim
  · exact (hn i k hk).elim

theorem row_right (h : NoRepeat V x) (hn : ∀ i j, U.paint i j ≠ x) : OneRow U V x := by
  rintro i (_|_) (_|_) j k hj hk
  · exact (hn i j hj).elim
  · exact (hn i j hj).elim
  · exact (hn i k hk).elim
  · exact ⟨rfl,h _ _ _ hj hk⟩

theorem pass_row {U' V' : PaintedYoungDiagram} (l r : ℕ) (h : OneRow U V x)
    (hl : ∀ i j, U'.paint i j = x → U.paint i (j+l) = x)
    (hr : ∀ i j, V'.paint i j = x → V.paint i (j+r) = x) :
    OneRow U' V' x := by
  rintro i (_|_) (_|_) j k hj hk
  · exact ⟨rfl,Nat.add_right_cancel (h i .L .L _ _ (hl _ _ hj) (hl _ _ hk)).2⟩
  · cases (h i .L .R _ _ (hl _ _ hj) (hr _ _ hk)).1
  · cases (h i .R .L _ _ (hr _ _ hj) (hl _ _ hk)).1
  · exact ⟨rfl,Nat.add_right_cancel (h i .R .R _ _ (hr _ _ hj) (hr _ _ hk)).2⟩

abbrev OneColumn (U : PaintedYoungDiagram) (x : DRCSymbol) : Prop :=
  ∀ j i k, U.paint i j = x → U.paint k j = x → i = k

theorem crop_col (hx : 1 < x.layerOrd) (h : OneColumn U x) : OneColumn (crop U) x :=
  fun j i k hi hk ↦ h (j+1) i k (crop_high hx hi) (crop_high hx hk)

theorem refill_col (hx : 1 < x.layerOrd) (U : PaintedYoungDiagram)
    (hm : V.layerMonotone) (h : OneColumn V x) : OneColumn (refill U V hm) x :=
  fun j i k hi hk ↦ h j i k (refill_high hm hx hi) (refill_high hm hx hk)

end Redistribute
open Redistribute

variable (τ : PBP)

theorem sourceL (hl : descentSide τ.γ = .L) : Source τ.P τ.Q :=
  ⟨τ.mono_P,τ.mono_Q,τ.dot_match,fun i j k h g ↦ (τ.row_s i .L .L j k h g).2,
    no_s (by simp [hl]) τ.sym_Q⟩

theorem sourceR (hr : descentSide τ.γ = .R) : Source τ.Q τ.P :=
  ⟨τ.mono_Q,τ.mono_P,fun i j ↦ (τ.dot_match i j).symm,
    fun i j k h g ↦ (τ.row_s i .R .R j k h g).2,no_s (by simp [hr]) τ.sym_P⟩

def shiftP (hl : descentSide τ.γ = .L) : PBP where
  γ := τ.nextType
  P := crop τ.P
  Q := refill τ.P τ.Q τ.mono_Q
  sym_P := crop_sym τ.isLiftFrom_nextType τ.mono_P τ.sym_P
  sym_Q := refill_sym τ.isLiftFrom_nextType (by simp [hl]) τ.mono_Q τ.P τ.sym_Q
  dot_match := (τ.sourceL hl).matching
  mono_P := crop_mono τ.mono_P
  mono_Q := refill_mono τ.mono_P τ.mono_Q
  row_s := row_right (τ.sourceL hl).refill_one (fun _ _ ↦ crop_not_s τ.mono_P)
  row_r := pass_row 1 0 τ.row_r (fun _ _ ↦ crop_high (by decide))
    (fun _ _ ↦ refill_high τ.mono_Q (by decide))
  col_c_P := crop_col (by decide) τ.col_c_P
  col_c_Q := refill_col (by decide) _ τ.mono_Q τ.col_c_Q
  col_d_P := crop_col (by decide) τ.col_d_P
  col_d_Q := refill_col (by decide) _ τ.mono_Q τ.col_d_Q

def shiftQ (hr : descentSide τ.γ = .R) : PBP where
  γ := τ.nextType
  P := refill τ.Q τ.P τ.mono_P
  Q := crop τ.Q
  sym_P := refill_sym τ.isLiftFrom_nextType (by simp [hr]) τ.mono_P τ.Q τ.sym_P
  sym_Q := crop_sym τ.isLiftFrom_nextType τ.mono_Q τ.sym_Q
  dot_match := fun i j ↦ ((τ.sourceR hr).matching i j).symm
  mono_P := refill_mono τ.mono_Q τ.mono_P
  mono_Q := crop_mono τ.mono_Q
  row_s := row_left (τ.sourceR hr).refill_one (fun _ _ ↦ crop_not_s τ.mono_Q)
  row_r := pass_row 0 1 τ.row_r (fun _ _ ↦ refill_high τ.mono_P (by decide))
    (fun _ _ ↦ crop_high (by decide))
  col_c_P := refill_col (by decide) _ τ.mono_P τ.col_c_P
  col_c_Q := crop_col (by decide) τ.col_c_Q
  col_d_P := refill_col (by decide) _ τ.mono_P τ.col_d_P
  col_d_Q := crop_col (by decide) τ.col_d_Q

/-- The naive descent is defined for every PBP. -/
def naive : PBP :=
  if hl : descentSide τ.γ = .L then τ.shiftP hl
  else τ.shiftQ (by cases h : descentSide τ.γ <;> simp_all)

theorem naive_L (h : descentSide τ.γ = .L) : τ.naive = τ.shiftP h :=
  dite_eq_left h

theorem naive_R (h : descentSide τ.γ = .R) : τ.naive = τ.shiftQ h :=
  dite_eq_right (by rw [h]; decide)

@[simp] theorem naive_label : τ.naive.γ = τ.nextType := by
  unfold naive; split <;> rfl

@[simp] theorem naive_P : τ.naive.P.shape = τ.nextShapeP := by
  unfold naive nextShapeP; split <;> simp_all [shiftP,shiftQ,crop,refill]

@[simp] theorem naive_Q : τ.naive.Q.shape = τ.nextShapeQ := by
  cases he : descentSide τ.γ
  · rw [naive_L _ he, nextShapeQ,he]; rfl
  · rw [naive_R _ he, nextShapeQ,he]; rfl

theorem Q_low (hg : τ.γ = .C ∨ τ.γ = .D) (i j : ℕ) :
    (τ.Q.paint i j).layerOrd ≤ 1 := by
  by_cases hm : (i,j) ∈ τ.Q.shape
  · have ht := τ.sym_Q _ _ hm
    rcases hg with hg | hg <;> rw [hg] at ht <;>
      cases he : τ.Q.paint i j <;> simp [he,DRCSymbol.allowed,DRCSymbol.layerOrd] at ht ⊢
  · rw [τ.Q.paint_outside _ _ hm]; decide

theorem Q_low_col (hg : τ.γ = .C ∨ τ.γ = .D) (j : ℕ) :
    dotScolLen τ.Q j = τ.Q.shape.colLen j := by
  apply eq_of_forall_lt_iff
  intro i
  rw [low τ.mono_Q,← YoungDiagram.mem_iff_lt_colLen,and_iff_left (τ.Q_low hg i j)]

theorem naive_D (hg : τ.γ = .D) (i j : ℕ) :
    τ.naive.P.paint i j = τ.descentPaintL_DC i j ∧
    τ.naive.Q.paint i j = τ.descentPaintR_DC i j := by
  have he : τ.Q.paint i j = .dot := by
    by_cases hm : (i,j) ∈ τ.Q.shape
    · exact τ.Q_all_dot_of_D hg i j hm
    · exact τ.Q.paint_outside _ _ hm
  rw [naive_L _ (by rw [hg]; rfl)]
  refine ⟨rfl,?_⟩
  simp only [shiftP,refill,descentPaintR_DC,τ.Q_low_col (Or.inr hg),he]

theorem naive_B (hg : τ.γ = .Bplus ∨ τ.γ = .Bminus) (i j : ℕ) :
    τ.naive.P.paint i j = τ.descentPaintL_BM i j ∧
    τ.naive.Q.paint i j = τ.descentPaintR_BM i j := by
  rw [naive_R _ (by rcases hg with h|h <;> rw [h] <;> rfl)]
  exact ⟨rfl,rfl⟩

theorem naive_M (hg : τ.γ = .M) (i j : ℕ) :
    τ.naive.P.paint i j = τ.descentPaintL_MB i j ∧
    τ.naive.Q.paint i j = τ.descentPaintR_MB i j := by
  rw [naive_L _ (by rw [hg]; rfl)]
  exact ⟨rfl,rfl⟩

theorem naive_C (hg : τ.γ = .C) (i j : ℕ) :
    τ.naive.P.paint i j = τ.descentPaintL_CD i j ∧
    τ.naive.Q.paint i j = τ.descentPaintR_CD i j := by
  rw [naive_R _ (by rw [hg]; rfl)]
  simp only [shiftQ,refill,crop,τ.Q_low_col (Or.inl hg),descentPaintL_CD,descentPaintR_CD,
    true_and]
  split
  · rfl
  · rename_i hn
    exact τ.Q.paint_outside _ _ (fun h ↦ hn (YoungDiagram.mem_iff_lt_colLen.mp h))

end PBP
