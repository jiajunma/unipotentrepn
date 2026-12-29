import CombUnipotent.Annihilator.RootStringFull

/-! # Descent along a string with nonzero raising coefficients
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem string_descent (E F : End ℂ V) (x : V) (U : Submodule ℂ V)
  (hs : ∀ y ∈ U, E y ∈ U) (c : ℕ → ℂ) (hc : ∀ i, c i ≠ 0)
  (he : ∀ i : ℕ, E ((F^(i+1)) x) = c i • ((F^i) x)) (j : ℕ) (hj : (F^j) x ∈ U) :
  x ∈ U := by
  revert hj
  induction j with
  | zero =>
    intro hj
    simpa using hj
  | succ j ih =>
    intro hj
    apply ih
    have h₀ := hs _ hj
    rw [he] at h₀
    have h := U.smul_mem (c j)⁻¹ h₀
    rwa [inv_smul_smul₀ (hc j)] at h

theorem negative_step (H E F : End ℂ V) (x : V) (μ : ℂ) (hm : ∀ n : ℕ, μ ≠ n)
  (hef : ∀ y, E (F y) = F (E y) + H y)
  (hf : ∀ y, H (F y) = F (H y) + (-2 : ℂ) • F y)
  (he : E x = 0) (hh : H x = μ • x) :
  ∃ c : ℕ → ℂ, (∀ i, c i ≠ 0) ∧ ∀ i : ℕ, E ((F^(i+1)) x) = c i • ((F^i) x) := by
  refine ⟨fun i ↦ ((i : ℂ) + 1) * (μ - (i : ℂ)), fun i ↦ ?_, ?_⟩
  · refine mul_ne_zero ?_ (sub_ne_zero.mpr (hm i))
    exact_mod_cast Nat.succ_ne_zero i
  · apply sl2_step H E F μ hef x he
    intro n
    rw [string_weight H F μ (-2) hf x hh n]
    congr 1
    ring

end BMSZ.Counting.Continuation.AV.StringOperator
