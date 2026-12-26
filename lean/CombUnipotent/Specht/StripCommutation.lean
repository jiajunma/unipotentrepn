import CombUnipotent.Specht.StripSwitch

/-! # Commuting one box past a horizontal strip -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

def previous (P : YoungDiagram) :=
  (down P (P.card - 1)).filter fun S ↦ S.card + 1 = P.card

@[simp] theorem mem_previous : S ∈ previous P ↔ S.card + 1 = P.card ∧ Horizontal S P := by
  simp only [previous,mem_filter,mem_down]
  exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨by omega,h.2⟩,h.1⟩⟩

def corners (P Q : YoungDiagram) (n : ℕ) := (up P (n+1)).filter (Horizontal Q)

@[simp] theorem mem_corners : R ∈ corners P Q n ↔
    R.card = n+1 ∧ Horizontal P R ∧ Horizontal Q R := by
  simp [corners,and_assoc]

theorem Square.upper_unique {k : ℕ} {R' : YoungDiagram}
    (h : Square P Q R S k) (h' : Square P Q R' S k) : R = R' := h.raise_eq.symm.trans h'.raise_eq

theorem Square.determined {k : ℕ} {R' S' : YoungDiagram}
    (h : Square P Q R S k) (h' : Square P Q R' S' k) (e : S = S') : R = R' := by
  subst S'
  exact h.upper_unique h'

/-- The zero excess terms correspond exactly to the ordinary opposite corners. -/
theorem flat_count (P : YoungDiagram) (hq : Q.card = n) :
    #((corners P Q n).filter fun R ↦ gap P Q R = 0) =
      #((previous P).filter fun S ↦ Horizontal S Q) := by
  have edge (R) (hr : R ∈ corners P Q n) := mem_corners.mp hr
  let f (R) (hr : R ∈ corners P Q n) :=
    lowered P Q R (edge R hr).2.1 (edge R hr).2.2
  have hs (R) (hr : R ∈ corners P Q n) (he : gap P Q R = 0) :
      Square P Q R (f R hr) 0 :=
    he ▸ lower_square (edge R hr).2.1 (edge R hr).2.2
  refine card_bij (fun R hr ↦ f R (mem_filter.mp hr).1) ?_ ?_ ?_
  · intro R hr
    obtain ⟨hr,he⟩ := mem_filter.mp hr
    have h := hs R hr he
    have := h.size
    have := (edge R hr).1
    exact mem_filter.mpr ⟨mem_previous.mpr ⟨by omega,h.leftDown⟩,h.rightDown⟩
  · intro R hr R' hr' e
    exact (hs R (mem_filter.mp hr).1 (mem_filter.mp hr).2).determined
      (hs R' (mem_filter.mp hr').1 (mem_filter.mp hr').2) e
  · intro S ht
    obtain ⟨hm,hg⟩ := mem_filter.mp ht
    obtain ⟨he,hf⟩ := mem_previous.mp hm
    have h := raise_square hf hg 0
    have := h.size
    exact ⟨_,mem_filter.mpr ⟨mem_corners.mpr ⟨by omega,h.leftUp,h.rightUp⟩,h.gap_eq⟩,h.lower_eq⟩

/-- Positive excess forces k=1 and the lower corner to equal P. -/
theorem extra_square (hq : Q.card = n) (h : R ∈ corners P Q n) (hg : gap P Q R ≠ 0) :
    Square P Q R P 1 := by
  obtain ⟨he,h₁,h₂⟩ := mem_corners.mp h
  have s := lower_square h₁ h₂
  have := s.size
  have := card_mono s.leftDown
  rwa [horizontal_eq s.leftDown (by omega),show gap P Q R = 1 by omega] at s

theorem extra_count (P : YoungDiagram) (hq : Q.card = n) :
    #((corners P Q n).filter fun R ↦ ¬gap P Q R = 0) =
      if Horizontal P Q then 1 else 0 := by
  split
  · next h =>
    have s := raise_square (horizontal_self P) h 1
    have := s.size
    refine card_eq_one.mpr ⟨raised P Q P (horizontal_self P) h 1,?_⟩
    ext R
    rw [mem_singleton,mem_filter]
    exact ⟨fun hr ↦ (extra_square hq hr.1 hr.2).upper_unique s, by
      rintro rfl
      exact ⟨mem_corners.mpr ⟨by omega,s.leftUp,s.rightUp⟩,by rw [s.gap_eq]; decide⟩⟩
  · next h =>
    exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun R hr ↦
      h (extra_square hq (mem_filter.mp hr).1 (mem_filter.mp hr).2).rightDown)

theorem corner_rule (P : YoungDiagram) (hq : Q.card = n) :
    #(corners P Q n) = #((previous P).filter fun S ↦ Horizontal S Q) +
      if Horizontal P Q then 1 else 0 := by
  rw [← flat_count P hq,← extra_count P hq]
  exact (card_filter_add_card_filter_not _).symm

end BMSZ.Counting.Pieri
