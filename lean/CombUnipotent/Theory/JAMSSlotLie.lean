import CombUnipotent.Theory.JAMSSlotEntries

/-! # Membership and support in the actual matrix Lie algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem slotVector_mem {f : Family} {n : ℕ} (hc : classicalSize f n) (i j : Fin n) :
    slotVector f i j ∈ skewAdjointMatricesLieSubalgebra (f.gram n) := by
  apply (classical_entry (f := f) _).mpr
  intro a b
  have h : ∀ u v : ℂ,
      gramSign f a * (u - gramSign f a * gramSign f b * v) =
        -(gramSign f b * (v - gramSign f a * gramSign f b * u)) := by
    intro u v
    linear_combination -(gramSign f b * v) * gram_sign_sq hc a -
      (gramSign f a * u) * gram_sign_sq hc b
  simp only [slotVector, Matrix.of_apply, Fin.rev_rev, gram_reflect_product hc]
  exact h _ _

theorem slotVector_nonzero {f : Family} {n : ℕ} (hc : classicalSize f n) {i j : Fin n} (h : (i,j) ∈
    classicalSlots f n)  :
    slotVector f i j i j ≠ 0 := by
  rcases (mem_classicalSlots i j).mp h with ⟨hij, hji | h_end⟩
  · rw [slot_interior_entry hji.ne]
    exact one_ne_zero
  · rcases h_end with ⟨hf, hj⟩
    subst f
    subst j
    rcases hc with hfo | ⟨_, hn⟩
    · simp at hfo
    · rw [slot_endpoint_entry hn i]
      norm_num

theorem slotVector_upper {f : Family} {n : ℕ} {i j : Fin n} (hij : i < j) :
    ∀ a b : Fin n, b < a → slotVector f i j a b = 0 := by
  intro a b hba
  by_contra h
  exact (lt_asymm (slot_upper_order hij (slot_support h))) hba

end BMSZ.Theory.Paper.JAMS.Family
