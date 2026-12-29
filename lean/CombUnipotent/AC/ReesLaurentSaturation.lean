import CombUnipotent.AC.ReesPowerClear
import CombUnipotent.AC.ReesPowerValues
import CombUnipotent.AC.ReesIterated
import Mathlib.Analysis.Complex.Basic

/-! # The localization kernel is exactly the power saturation
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M X : Type} [Ring A] [AddCommGroup M] [Module A M] [Module ℂ M]
    [AddCommGroup X] [Module ℂ X] (p q : End A M) (h : Commute p q)
    (j : M →ₗ[ℂ] (ℤ → X)) (hp : ∀ x i, j (p x) i = j x (i-1))
    (hq : ∀ x, j (q x) = 0)
    (hz : ∀ x, j x = 0 → ∃ n : ℕ, (p ^ n) x ∈ q.range)

include h hp hq hz in
theorem laurent_saturation (x : M) : j x = 0 ↔ x ∈ saturation p q.range := by
  rw [saturation_mem p q.range (range_stable p q h)]
  refine ⟨hz x,?_⟩
  rintro ⟨n,y,hy⟩
  apply power_clear j p hp x n
  rw [← pow_apply_eq_iterate,← hy]
  exact hq y

include hp in
theorem laurent_power (n : ℕ) (x : M) (i : ℤ) : j ((p^n) x) i = j x (i-n) := by
  rw [pow_apply_eq_iterate]
  exact shift_of_clear j p hp x n i

end BMSZ.AC.Rees
