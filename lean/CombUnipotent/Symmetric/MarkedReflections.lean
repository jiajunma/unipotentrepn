import CombUnipotent.Symmetric.MarkedImaginary

/-! # Generate the imaginary Weyl group by removing one moved letter at a time -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv OAI.Saxl
open scoped Classical

variable {n : ℕ} (x : Marked n) (u : Bool) {i j k : Fin n}

/-- Two letters lie in the same component for the imaginary reflections. -/
def linked (i j : Fin n) := i = j ∨ x.imaginary u i j

theorem linked_symm (h : x.linked u i j) : x.linked u j i := by
  rcases h with rfl | hi
  · exact Or.inl rfl
  right
  cases u
  · obtain ⟨hne, he⟩ := (x.linear_iff _ _).mp hi
    exact (x.linear_iff _ _).mpr ⟨hne.symm, ((x.partner_eq _ _).mp he).symm⟩
  · obtain ⟨hne, ha, hb⟩ := (x.unitary_iff _ _).mp hi
    exact (x.unitary_iff _ _).mpr ⟨hne.symm, hb, ha⟩

theorem linked_trans (a : x.linked u i j) (b : x.linked u j k) : x.linked u i k := by
  rcases a with rfl | ha
  · exact b
  rcases b with rfl | hb
  · exact Or.inr ha
  cases u
  · have he := ((x.partner_eq _ _).mp ((x.linear_iff _ _).mp ha).2)
    exact Or.inl (he.trans ((x.linear_iff _ _).mp hb).2)
  · by_cases he : i = k
    · exact Or.inl he
    exact Or.inr ((x.unitary_iff _ _).mpr
      ⟨he, ((x.unitary_iff _ _).mp ha).2.1, ((x.unitary_iff _ _).mp hb).2.2⟩)

theorem linked_swap (a : x.linked u i j) (k : Fin n) : x.linked u k (swap i j k) := by
  by_cases hi : k = i
  · rw [hi, swap_apply_left]
    exact a
  by_cases hj : k = j
  · rw [hj, swap_apply_right]
    exact x.linked_symm u a
  exact Or.inl (swap_apply_of_ne_of_ne hi hj).symm

theorem linked_of_mem {g : S n} (h : g ∈ x.imaginaryWeyl u) :
    ∀ i, x.linked u i (g i) := by
  unfold imaginaryWeyl at h
  induction h using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨i, j, hi, rfl⟩ := hs
    exact x.linked_swap u (.inr hi)
  | one => exact fun _ ↦ .inl rfl
  | mul p q _ _ hp hq => exact fun k ↦ x.linked_trans u (hq k) (hp (q k))
  | inv p _ hp =>
    intro k
    exact x.linked_symm u (by simpa using hp (p⁻¹ k))

theorem mem_of_linked (g : S n) (h : ∀ i, x.linked u i (g i)) :
    g ∈ x.imaginaryWeyl u := by
  by_cases he : ∀ i, g i = i
  · rw [show g = 1 from Equiv.ext he]
    exact Subgroup.one_mem _
  obtain ⟨i, hi⟩ := not_forall.mp he
  have hs : swap i (g i) ∈ x.imaginaryWeyl u :=
    Subgroup.subset_closure (show swap i (g i) ∈ x.reflections u from
      ⟨i, g i, (h i).resolve_left (Ne.symm hi), rfl⟩)
  have hm : swap i (g i) * g ∈ x.imaginaryWeyl u :=
    mem_of_linked (swap i (g i) * g) (fun k ↦
      x.linked_trans u (h k) (x.linked_swap u (h i) (g k)))
  exact (mul_mem_cancel_left hs).mp hm
termination_by g.supportFinset.card
decreasing_by exact Perm.card_supportFinset_swap_mul hi

theorem imaginary_sign (g : x.bare.stab) (h : g.val ∈ x.imaginaryWeyl u) :
    x.bare.imSign u g = signC g.val := by
  have he : x.bare.restrict u g = g.val := by
    apply Equiv.ext
    intro i
    change (if x.partner i = i ↔ u = true then g.val i else i) = g.val i
    rcases x.linked_of_mem u h i with hi | hi
    · exact ite_eq_left_iff.mpr fun _ ↦ hi
    apply ite_eq_left
    cases u
    · obtain ⟨hn, hp⟩ := (x.linear_iff _ _).mp hi
      simp [hp, hn.symm]
    · simp [((x.unitary_iff _ _).mp hi).2.1]
  rw [imSign, MonoidHom.comp_apply, he]

end BMSZ.Counting.Symmetric.Marked
