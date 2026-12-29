import CombUnipotent.CountingProof.DualModels
import CombUnipotent.Classical.Models

/-! # Exact admissible dimensions in the dual table

For every complex vector space of the required dimension, pull
back the existing complex symplectic or symmetric form from the
standard coordinates. This imposes no additional rank constraint.
The even rank in the quaternionic linear row is an input from the
real group in the table.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open BMSZ.ClassicalSpace

theorem alternating_dimension (h : formKind f = .alternating) :
    dimension n f = 2*n := by
  cases f with
  | classical s => cases s <;> first | rfl | cases h
  | _ => cases h

theorem alternating_form (hd : finrank ℂ V = 2*n) :
    ∃ B : LinearMap.BilinForm ℂ V, B.Nondegenerate ∧ B.IsAlt := by
  have he : finrank ℂ (Coord n × Coord n) = finrank ℂ V := by
    rw [finrank_prod, hd, finrank_pi, Fintype.card_fin, two_mul]
  let e := LinearEquiv.ofFinrankEq _ _ he
  let C := symplectic n
  refine ⟨LinearMap.BilinForm.congr e C.B, LinearMap.BilinForm.Nondegenerate.congr e
    C.nondegenerate, fun x ↦ ?_⟩
  have h := C.B_swap (e.symm x) (e.symm x)
  rw [show C.ε = -1 from rfl, neg_one_mul] at h
  exact self_eq_neg.mp h

theorem symmetric_form (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ B : LinearMap.BilinForm ℂ V, B.Nondegenerate ∧ B.IsSymm := by
  let d := finrank ℂ V
  have he : finrank ℂ (Coord d) = finrank ℂ V := by rw [finrank_pi, Fintype.card_fin]
  let e := LinearEquiv.ofFinrankEq _ _ he
  let C := compactOrthogonal d
  refine ⟨LinearMap.BilinForm.congr e C.B, LinearMap.BilinForm.Nondegenerate.congr e
    C.nondegenerate, ⟨fun x y ↦ ?_⟩⟩
  have h := C.B_swap (e.symm y) (e.symm x)
  rw [show C.ε = 1 from rfl, one_mul] at h
  exact h

theorem model_exists_iff :
    Nonempty (Model n f V) ↔
      finrank ℂ V = dimension n f ∧ (f = .AH → n % 2 = 0) := by
  constructor
  · rintro ⟨D⟩
    exact ⟨D.size, D.quaternionic⟩
  rintro ⟨hd, hh⟩
  cases h : formKind f with
  | linear =>
    exact ⟨⟨hd, hh, 0, fun _ ↦ rfl, (by simp [h]),
      (by simp [h])⟩⟩
  | alternating =>
    obtain ⟨B, hb⟩ := alternating_form (hd.trans (alternating_dimension h))
    exact ⟨⟨hd, hh, B, (by simp [h]), fun _ ↦ hb,
      (by simp [h])⟩⟩
  | orthogonal =>
    obtain ⟨B, hb⟩ := symmetric_form V
    exact ⟨⟨hd, hh, B, (by simp [h]), (by simp [h]),
      fun _ ↦ hb⟩⟩

end BMSZ.Counting.DualGroup
