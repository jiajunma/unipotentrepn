import CombUnipotent.Cartans.SpTranslation

/-! # The bad and good coordinate counts on symplectic Cartans -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

open Sum

variable {T A B G : Type} {m : Bool} {k : ℕ}
  [Fintype T] [Fintype A] [Fintype B] [Fintype G]

/-- The first argument counts integral slots and the second half-integral slots.
Compact slots all go to the good block. -/
def badSize (m : Bool) (i j : ℕ) := if m then i else j

def goodSize (m : Bool) (i j k : ℕ) := (if m then j else i) + k

def halfCount (x : Assignment T A) := 2*x.t₂ + x.a'

theorem bad_coordinates (m : Bool) (k : ℕ) (x : Assignment T A) :
    occurrences (goodAt (k := k) m x) false = badSize m x.badCount (halfCount x) := by
  have hi (a : A) : (if (x.split a).half = false then 1 else 0 : ℕ) =
      (if x.colors a = some false then 1 else 0) + (if x.colors a = some true then 1 else 0) := by
    unfold Assignment.colors SplitSlot.color
    cases (x.split a).half <;> cases (x.split a).minus <;> simp
  have hj (a : A) : (if (x.split a).half = true then 1 else 0 : ℕ) =
      (if x.colors a = none then 1 else 0) := by
    unfold Assignment.colors SplitSlot.color
    cases (x.split a).half <;> simp
  cases m
  · simp only [badSize,halfCount,Assignment.t₂,Assignment.a',occurrences_eq,
      Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,goodAt,halves,
      beq_false,Bool.not_eq_false',Bool.false_eq_true,↓reduceIte,sum_add_distrib,
      sum_const_zero,zero_add,two_mul]
    congr 1
    exact sum_congr rfl fun i _ ↦ hj i
  · simp only [badSize,Assignment.badCount,Assignment.t₁,Assignment.c,Assignment.d,
      occurrences_eq,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,goodAt,halves,
      beq_true, Bool.true_eq_false,↓reduceIte,sum_add_distrib,sum_const_zero,zero_add,
      two_mul,add_assoc]
    congr 1
    congr 1
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ hi i

theorem good_coordinates (m : Bool) (k : ℕ) (x : Assignment T A) :
    occurrences (goodAt (k := k) m x) true = goodSize m x.badCount (halfCount x) k := by
  have ht := occurrences_total (goodAt (k := k) m x)
  rw [Fintype.sum_bool,bad_coordinates] at ht
  simp only [Space,Axes,Doubled,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool] at ht
  have := x.complex_count
  have := x.split_count
  unfold badSize Assignment.badCount halfCount at ht
  unfold goodSize Assignment.badCount halfCount
  cases m <;> simp only [Bool.false_eq_true,↓reduceIte] at ht ⊢ <;> omega

theorem color_counts (B G : Type) [Fintype B] [Fintype G] :
    occurrences (Sum.isRight (α := B) (β := G)) false = Fintype.card B ∧
    occurrences (Sum.isRight (α := B) (β := G)) true = Fintype.card G := by
  simp only [occurrences_eq,Fintype.sum_sum_type]
  simp

variable {e : B ⊕ G ≃ Space T A k}

theorem ParameterFrame.sizes (v : ParameterFrame m e) :
    badSize m v.data.badCount (halfCount v.data) = Fintype.card B ∧
    goodSize m v.data.badCount (halfCount v.data) k = Fintype.card G := by
  have he : goodAt m v.data ∘ (e.trans v.chart.π) = Sum.isRight := funext v.compatible
  rw [← bad_coordinates m k,← good_coordinates m k,
    ← occurrences_reindex _ (e.trans v.chart.π),he]
  exact color_counts B G

theorem realized (m : Bool) (e : B ⊕ G ≃ Space T A k) (x : Assignment T A)
    (hb : badSize m x.badCount (halfCount x) = Fintype.card B)
    (hg : goodSize m x.badCount (halfCount x) k = Fintype.card G) :
    ∃ v : ParameterFrame m e, v.data = x := by
  have he : occurrences (Sum.isRight ∘ e.symm) = occurrences (goodAt (k := k) m x) := by
    rw [occurrences_reindex]
    funext i
    cases i
    · rw [bad_coordinates,hb,(color_counts B G).1]
    · rw [good_coordinates,hg,(color_counts B G).2]
  obtain ⟨p,hp⟩ := (occurrences_iff _ _).mp he
  refine ⟨⟨permute p,x,fun i ↦ ?_⟩,rfl⟩
  simpa using hp (e i)

end BMSZ.Counting.CartanSp
