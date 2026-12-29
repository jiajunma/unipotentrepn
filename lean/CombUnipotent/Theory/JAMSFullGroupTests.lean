import CombUnipotent.Theory.JAMSCurveAction
import CombUnipotent.Theory.JAMSOrthogonalComponent

/-! # The disconnected orthogonal group and the covered stability tests -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

theorem orthogonal_negative (m : ℕ) :
    ∃ g : Family.orthogonal.fullGroup (m+2), g.val.val.det = -1 := by
  let σ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (0 : Fin (m + 2)) (Fin.last (m + 1))
  have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_zero, Fin.val_last] at hv
    omega
  have hd : (σ.permMatrix ℂ).det = -1 := by
    dsimp only [σ]
    exact swap_det hne
  have hi : IsUnit (σ.permMatrix ℂ) := by
    rw [Matrix.isUnit_iff_isUnit_det, hd]
    simp
  refine ⟨⟨hi.unit, ?_⟩, hd⟩
  change (σ.permMatrix ℂ)ᵀ * Family.orthogonal.gram (m + 2) * σ.permMatrix ℂ = Family.orthogonal.gram (m + 2)
  rw [orthogonal_gram_rev]
  exact perm_gram σ (@Fin.revPerm (m + 2)) (rev_swap (m + 1)).symm

theorem covered_fixed {n : ℕ} (u : Family.linear.U n) :
    u ∈ Family.linear.invariants n ↔ ∀ g : detCover n, coveredAction n g u = u := by
  rw [invariants_iff]
  constructor
  · intro h g
    exact h (coveredAction n g) ((covered_adjoint_iff _).mpr ⟨g, rfl⟩)
  · intro h a ha
    obtain ⟨g, hg⟩ := (covered_adjoint_iff a).mp ha
    rw [← hg]
    exact h g

theorem covered_over {n : ℕ} (l : List ℤ) (I : TwoSidedIdeal (Family.linear.U n)) :
    Over l I ↔ I ≠ ⊤ ∧ Family.linear.kernel n l ⊆ I ∧ ∀ g : detCover n, ∀ u ∈ I, coveredAction n
      g u ∈ I := by
  unfold Over
  constructor
  · rintro ⟨hI, hk, ha⟩
    refine ⟨hI, hk, ?_⟩
    intro g u hu
    exact ha (coveredAction n g) ((covered_adjoint_iff _).mpr ⟨g, rfl⟩) u hu
  · rintro ⟨hI, hk, hg⟩
    refine ⟨hI, hk, ?_⟩
    intro a ha u hu
    obtain ⟨g, rfl⟩ := (covered_adjoint_iff a).mp ha
    exact hg g u hu

theorem over_iff_full {f : Family} {n : ℕ} (l : List ℤ) (I : TwoSidedIdeal (f.U n)) :
    Over l I ↔ I ≠ ⊤ ∧ f.kernel n l ⊆ I ∧ ∀ g : f.fullGroup n, ∀ u ∈ I, f.fullAction n g u ∈ I
      := by
  unfold Over
  rw [stable_iff I]

end BMSZ.Theory.Paper.JAMS.Family
