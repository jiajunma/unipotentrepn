import CombUnipotent.AC.ReesLaurentSaturation
import CombUnipotent.AC.ReesShiftedKernel

/-! # The two-step reduction has precisely the shifted-image kernel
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

include hp hq hz in
theorem special_shift (x : M) :
    specialize p q h x = 0 ↔ ∃ y, ∀ i, j x i = j y (i-1) := by
  rw [specialize_zero,denominator,Submodule.mem_sup,shifted_kernel j p hp x]
  constructor
  · rintro ⟨u,⟨y,rfl⟩,z,hz',rfl⟩
    refine ⟨y,?_⟩
    rw [add_sub_cancel_left]
    exact (laurent_saturation p q h j hp hq hz z).mpr hz'
  · rintro ⟨y,hy⟩
    exact ⟨p y,⟨y,rfl⟩,x-p y,(laurent_saturation p q h j hp hq hz _).mp hy,by abel⟩

end BMSZ.AC.Rees
