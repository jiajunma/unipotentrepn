import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Averaging preserves a linear section
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem averaged_section {G : Type} [Group G]
    (v : G →* End ℂ X) (u : G →* End ℂ Y)
    (j A : Y →ₗ[ℂ] X) (R : Dual ℂ (G → ℂ))
    (ha : ∀ y, ∀ l : Dual ℂ X, l (A y) = R (fun g ↦ l (v g⁻¹ (j (u g y)))))
    (hR : ∀ c, R (fun _ ↦ c) = c)
    (q : X →ₗ[ℂ] Y) (he : ∀ g x, q (v g x) = u g (q x))
    (hj : ∀ y, q (j y) = y) :
  ∀ y, q (A y) = y := by
  intro y
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, sub_eq_zero]
  have hconst : (fun g ↦ l (q (v g⁻¹ (j (u g y))))) = fun _ ↦ l y := by
    funext g
    have e : u g⁻¹ (u g y) = y := by
      change (u g⁻¹ * u g) y = y
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [he, hj, e]
  calc
    l (q (A y)) = R (fun g ↦ l (q (v g⁻¹ (j (u g y))))) := by
      simpa only [LinearMap.comp_apply] using ha y (l.comp q)
    _ = R (fun _ ↦ l y) := by rw [hconst]
    _ = l y := hR (l y)

end BMSZ.AC.Rees
