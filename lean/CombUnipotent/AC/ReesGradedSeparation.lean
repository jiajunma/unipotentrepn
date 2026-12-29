import CombUnipotent.Analysis.IntegralGoodFibre
import CombUnipotent.Analysis.IntegralMomentSupport

/-! # Separation of the augmentation filtration by degree projections
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment
open scoped Classical

variable {V M : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup M]
    [Module (Poly V) M] [Module ℂ M]

theorem graded_separation (E : ℕ → Module.End ℂ M) (he : ∀ x : M, (∀ n, E n x = 0) → x = 0)
    (hl : ∀ x : M, ∀ n : ℕ, (∀ k < n, E k x = 0) →
      ∀ p : Poly V, ∀ k ≤ n, E k (p • x) = ev 0 p • E k x) :
  ∀ x : M, (∀ n, x ∈ power M (point (0 : End ℂ V)).asIdeal n) → x = 0 := by
  have h : ∀ n : ℕ, ∀ y : M,
      y ∈ power M (point (0 : End ℂ V)).asIdeal n →
      ∀ k < n, E k y = 0 := by
    intro n
    induction n with
    | zero =>
      intro y hy k hk
      exact (Nat.not_lt_zero k hk).elim
    | succ n ih =>
      intro y hy k hk
      rw [power_succ] at hy
      refine Submodule.smul_induction_on hy ?_ ?_
      · intro p hp z hz
        have hp0 : ev 0 p = 0 := hp
        rw [hl z n (ih z hz) p k (Nat.le_of_lt_succ hk), hp0, zero_smul]
      · intro a b ha hb
        rw [map_add, ha, hb, add_zero]
  intro x hx
  apply he x
  intro k
  exact h (k + 1) x (hx (k + 1)) k (Nat.lt_succ_self k)

end BMSZ.AC.Rees
