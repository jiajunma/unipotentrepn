import CombUnipotent.Symmetric.MarkedMatchDelta
import CombUnipotent.Symmetric.MarkedMatchFamily
import CombUnipotent.Symmetric.MarkedReadFamily

/-! # A single translate of the split signs detects transport of a whole family -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Matches
open scoped Classical

variable {n : ℕ} {x y : Marked n} {σ : S n} {v w : Fin n → ℤ}
  (hp : x.Matches y σ) (h : arrange σ w = v)

theorem relabel_signAt (i : Fin n) (hi : x.partner i = i) :
    hp.relabel false (x.signAt i hi) = y.signAt (σ i) ((hp.fixed_iff i).mpr hi) := by
  apply torus_ext
  intro j
  obtain ⟨k, rfl⟩ := σ.surjective j
  simp only [relabel_apply, σ.symm_apply_apply, values_signAt, values_signAt, σ.injective.eq_iff]

theorem marking (δ : y.Ordinary false w) (ν : Fin n → ℤ) :
    σ • (hp.ordinary h false δ).marking (arrange σ ν) = δ.marking ν := by
  rw [move_iff]
  refine ⟨hp, ?_⟩
  intro i
  by_cases hi : x.partner i = i
  · have hj := (hp.fixed_iff i).mpr hi
    simp only [Ordinary.marking, dite_eq_left hi, dite_eq_left hj, ordinary_apply, relabel_signAt]
  · have hj := mt (hp.fixed_iff i).mp hi
    simp only [Ordinary.marking, dite_eq_right hi, dite_eq_right hj]

theorem ordinary_eq_iff (u : Bool) (γ : x.Ordinary u v) (δ : y.Ordinary u w) :
    γ = hp.ordinary h u δ ↔
      ∀ ν z, γ.atWeight (arrange σ ν) z = δ.atWeight ν (hp.relabel u z) := by
  constructor
  · rintro rfl
    exact hp.ordinary_apply h δ
  · intro e
    apply Ordinary.ext
    intro μ z
    obtain ⟨ν, rfl⟩ := (arrange σ).surjective μ
    rw [e, ordinary_apply]

include h in
theorem marking_iff (γ : x.Ordinary false v) (δ : y.Ordinary false w) (β : Fin n → ℤ) :
    (∀ ν z, γ.atWeight (arrange σ ν) z = δ.atWeight ν (hp.relabel false z)) ↔
      σ • γ.marking (arrange σ β) = δ.marking β := by
  rw [← hp.ordinary_eq_iff h, ← hp.marking h δ β]
  constructor
  · rintro rfl
    rfl
  · intro e
    have ht := (x.ordinary_iff false v).mp ⟨γ⟩
    apply (Ordinary.markings (arrange σ β) ht).injective
    exact Subtype.ext ((MulAction.injective σ) e)

end BMSZ.Counting.Symmetric.Marked.Matches
