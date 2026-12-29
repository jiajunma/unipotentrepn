import CombUnipotent.Symmetric.MarkedRootAction
import Mathlib.Tactic.NormNum

/-! # The nonzero weights and their root lines -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) {i j k l : Fin n}

theorem root_ne_zero (h : i ≠ j) : root B i j ≠ 0 := by
  intro e
  have hp := root_apply B (basisAxis B i) i j
  rw [e] at hp
  simp [coordinate_axis, h.symm] at hp

theorem root_self (i : Fin n) : root B i i = 0 := sub_self _

def RootVector (α : Dual K (diagonalLie B)) (f : End K V) : Prop :=
  f ≠ 0 ∧ ∀ d : diagonalLie B, ⁅d.val, f⁆ = α d • f

variable {B} {α : Dual K (diagonalLie B)} {f : End K V}

theorem RootVector.at_entry (h : RootVector B α f) (e : entry B f i j ≠ 0) :
    α = root B i j := by
  apply LinearMap.ext
  intro d
  apply mul_right_cancel₀ e
  rw [← entry_action, h.2, entry_smul]

theorem RootVector.position (h : RootVector B α f) (ha : α ≠ 0) :
    ∃ i j, i ≠ j ∧ α = root B i j ∧ entry B f i j ≠ 0 := by
  have hn : ∃ i j, entry B f i j ≠ 0 := by
    by_contra! hz
    exact h.1 (entry_ext B _ _ fun i j ↦ (hz i j).trans (entry_zero B i j).symm)
  obtain ⟨i, j, e⟩ := hn
  exact ⟨i, j, fun eq ↦ ha ((h.at_entry e).trans (eq ▸ root_self B i)), h.at_entry e, e⟩

variable (B)

theorem matrixUnit_root (i j : Fin n) : RootVector B (root B i j) (matrixUnit B i j) :=
  ⟨matrixUnit_ne_zero B i j, fun d ↦ unit_action B d i j⟩

variable [CharZero K]

theorem root_first (h : i ≠ j) (e : root B i j = root B k l) : i = k := by
  have he := DFunLike.congr_fun e (basisAxis B i)
  by_contra hn
  by_cases hl : i = l
  · subst l
    norm_num [root_apply, coordinate_axis, h.symm, Ne.symm hn] at he
  · simp [root_apply, coordinate_axis, h.symm, Ne.symm hn, Ne.symm hl] at he

theorem root_injective (h : i ≠ j) (e : root B i j = root B k l) : i = k ∧ j = l :=
  ⟨root_first B h e, root_first B (l := k) h.symm (by rw [← root_neg B i j, ← root_neg B k l, e])⟩

theorem root_vector_iff (h : i ≠ j) (f : End K V) :
    RootVector B (root B i j) f ↔ ∃ c : K, c ≠ 0 ∧ f = c • matrixUnit B i j := by
  constructor
  · intro hv
    have he (k l : Fin n) (hn : entry B f k l ≠ 0) : i = k ∧ j = l :=
      root_injective B h (hv.at_entry hn)
    obtain ⟨k, l, _, _, hn⟩ := hv.position (root_ne_zero B h)
    obtain ⟨rfl, rfl⟩ := he k l hn
    refine ⟨_, hn, entry_ext B _ _ ?_⟩
    intro k l
    rw [entry_smul, matrixUnit_entry]
    split
    · obtain ⟨rfl, rfl⟩ := ‹k = i ∧ l = j›
      rw [mul_one]
    · rename_i hne
      rw [mul_zero]
      by_contra hc
      exact hne ⟨(he k l hc).1.symm, (he k l hc).2.symm⟩
  · rintro ⟨c, hc, rfl⟩
    refine ⟨smul_ne_zero hc (matrixUnit_ne_zero B i j), fun d ↦ ?_⟩
    rw [lie_smul, unit_action, smul_comm]

end BMSZ.Counting.Symmetric.Marked.Cartan
