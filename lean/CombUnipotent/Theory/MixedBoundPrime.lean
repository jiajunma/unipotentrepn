import CombUnipotent.Theory.MixedBoundClosed

/-! # A nonzero product through an intermediate element -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical

variable {R : Type} [Ring R] {I J K : TwoSidedIdeal R}


def right (I : TwoSidedIdeal R) (x : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {y | ∀ r, x*r*y ∈ I}
    (fun _ ↦ by rw [mul_zero]; exact I.zero_mem)
    (fun {a b} ha hb r ↦ by rw [mul_add]; exact I.add_mem (ha r) (hb r))
    (fun {a} ha r ↦ by rw [mul_neg]; exact I.neg_mem (ha r))
    (fun {a b} hb r ↦ by rw [← mul_assoc,mul_assoc x]; exact hb _)
    (fun {a b} ha r ↦ by rw [← mul_assoc]; exact I.mul_mem_right _ _ (ha _))

def left (I J : TwoSidedIdeal R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | ∀ y ∈ J, x*y ∈ I}
    (fun _ _ ↦ by rw [zero_mul]; exact I.zero_mem)
    (fun {a b} ha hb y hy ↦ by rw [add_mul]; exact I.add_mem (ha y hy) (hb y hy))
    (fun {a} ha y hy ↦ by rw [neg_mul]; exact I.neg_mem (ha y hy))
    (fun {a b} hb y hy ↦ by rw [mul_assoc]; exact I.mul_mem_left _ _ (hb y hy))
    (fun {a b} ha y hy ↦ by rw [mul_assoc]; exact ha _ (J.mul_mem_left _ _ hy))

theorem mem_right {x y : R} : y ∈ right I x ↔ ∀ r, x*r*y ∈ I := by
  rw [right,TwoSidedIdeal.mem_mk']
  rfl

theorem mem_left {x : R} : x ∈ left I J ↔ ∀ y ∈ J, x*y ∈ I := by
  rw [left,TwoSidedIdeal.mem_mk']
  rfl

theorem Prime.sandwich (h : Prime I) {x y : R} (hx : x ∉ I) (hy : y ∉ I) :
    ∃ a : R, x*a*y ∉ I := by
  by_contra! hn
  have h₁ : I < right I x :=
    ⟨fun z hz ↦ mem_right.mpr fun _ ↦ I.mul_mem_left _ _ hz,
      fun e ↦ hy (e (mem_right.mpr hn))⟩
  have h₂ : I < left I (right I x) := by
    refine ⟨fun z hz ↦ mem_left.mpr fun _ _ ↦ I.mul_mem_right _ _ hz,fun e ↦ hx (e ?_)⟩
    refine mem_left.mpr fun z hz ↦ ?_
    simpa using mem_right.mp hz 1
  obtain ⟨a,ha,b,hb,hh⟩ := h.2 _ _ h₂ h₁
  exact hh (mem_left.mp ha b hb)

end BMSZ.Theory.MixedBound
