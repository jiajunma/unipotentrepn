import CombUnipotent.Theory.JAMSSlotMatrices

/-! # Support and coefficients of the two reflected matrix units -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem gram_reflect_product {f : Family} {n : ℕ} (hc : classicalSize f n) (a b : Fin n) :
    gramSign f b.rev * gramSign f a.rev = gramSign f a * gramSign f b := by
  rcases hc with h | ⟨h, hn⟩
  · subst f
    simp [orthogonal_sign]
  · subst f
    rw [symplectic_sign hn b, symplectic_sign hn a, neg_mul_neg]
    exact mul_comm _ _

theorem slot_support {f : Family} {n : ℕ} {i j a b : Fin n} (h : slotVector f i j a b ≠ 0) :
    (a = i ∧ b = j) ∨ (a = j.rev ∧ b = i.rev) := by
  by_cases h₁ : a = i ∧ b = j
  · exact Or.inl h₁
  · by_cases h₂ : b.rev = i ∧ a.rev = j
    · refine Or.inr ⟨?_, ?_⟩
      · simpa using congrArg Fin.rev h₂.2
      · simpa using congrArg Fin.rev h₂.1
    · exact (h (by simp [slotVector, h₁, h₂])).elim

theorem slot_interior_entry {f : Family} {n : ℕ} {i j : Fin n} (h : j ≠ i.rev) :
    slotVector f i j i j = 1 := by
  classical
  have h' : ¬(j.rev = i ∧ i.rev = j) := by
    rintro ⟨_, hij⟩
    exact h hij.symm
  simp [slotVector, h']

theorem slot_endpoint_entry {n : ℕ} (hn : Even n) (i : Fin n) :
    slotVector .symplectic i i.rev i i.rev = 2 := by
  have hs : gramSign Family.symplectic i * gramSign Family.symplectic i = 1 :=
    gram_sign_sq (f := .symplectic) (Or.inr ⟨rfl, hn⟩) i
  norm_num [slotVector, Matrix.of_apply, Fin.rev_rev, symplectic_sign hn i, hs, mul_neg]

theorem slot_upper_order {n : ℕ} {i j a b : Fin n} (hij : i < j) (h : (a = i ∧ b = j) ∨ (a = j.rev
    ∧ b = i.rev)) :
    a < b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hij
  · exact Fin.rev_lt_rev.mpr hij

end BMSZ.Theory.Paper.JAMS.Family
