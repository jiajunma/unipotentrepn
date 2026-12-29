import CombUnipotent.Annihilator.Growth

/-! # Reordering noncommuting words while retaining a nonempty tail -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open Module
open scoped Classical

variable {I J : Type}

variable {A : Type} [Ring A] [Algebra ℂ A] (y : I → A)

/-- The length lies in the half-open interval from m to n. -/
def interval (m n : ℕ) : Submodule ℂ A :=
  Submodule.span ℂ (word y '' {l | m ≤ l.length ∧ l.length < n})

theorem member {m n : ℕ} (l : List I) (h : m ≤ l.length) (k : l.length < n) :
    word y l ∈ interval y m n := Submodule.subset_span ⟨l,⟨h,k⟩,rfl⟩

theorem prepend {m n : ℕ} (i : I) {x : A} (hx : x ∈ interval y m n) :
    y i * x ∈ interval y m (n+1) := by
  unfold interval at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l,⟨h,k⟩,rfl⟩ := hz
    exact member y (i::l) (by simp; omega) (by simpa using k)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [mul_add]; exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem postpend {m n : ℕ} (l : List I) {x : A} (hx : x ∈ interval y m n) :
    x * word y l ∈ interval y m (l.length+n) := by
  unfold interval at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p,⟨h,k⟩,rfl⟩ := hz
    rw [show word y p * word y l = word y (p++l) by simp [word]]
    exact member y _ (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [add_mul]; exact Submodule.add_mem _ h k
  | smul c _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

variable {m : ℕ}
    (hc : ∀ i j, y i * y j - y j * y i ∈ interval y m 2)

include hc in
theorem swap_error {l p : List I} (e : l.Perm p) :
    word y l - word y p ∈ interval y m l.length := by
  induction e with
  | nil => rw [sub_self]; exact Submodule.zero_mem _
  | cons i _ ih =>
    rw [word_cons,word_cons,← mul_sub]
    exact prepend y i ih
  | swap i j l =>
    have hs := postpend y (m := m) (n := 2) l (hc j i)
    simpa only [word_cons,List.length_cons,sub_mul,mul_assoc] using hs
  | trans a b h k =>
    rw [← a.length_eq] at k
    simpa only [sub_add_sub_cancel] using (Submodule.add_mem _ h k)

include hc in
theorem rearrange (U : Submodule ℂ A)
    (h : ∀ l : List I, m ≤ l.length → ∃ p, l.Perm p ∧ word y p ∈ U)
    (l : List I) (hl : m ≤ l.length) : word y l ∈ U := by
  induction l using WellFounded.induction (measure (List.length (α := I))).wf with
  | _ l ih =>
    obtain ⟨p,hp,hU⟩ := h l hl
    have hu : interval y m l.length ≤ U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,⟨hm,hs⟩,rfl⟩
      exact ih s hs hm
    exact (Submodule.sub_mem_iff_left U hU).mp (hu (swap_error y hc hp))

end BMSZ.Counting.Continuation.AV.Word
