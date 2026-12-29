import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-! # Averaging the conjugates gives an intertwiner
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

theorem averaged_equivariant {G : Type} [Group G]
    (v : G →* End ℂ X) (u : G →* End ℂ Y)
    (j A : Y →ₗ[ℂ] X) (R : Dual ℂ (G → ℂ))
    (ha : ∀ y, ∀ l : Dual ℂ X, l (A y) = R (fun g ↦ l (v g⁻¹ (j (u g y)))))
    (hi : ∀ y, ∀ l : Dual ℂ X, ∀ h : G,
      R (fun g ↦ l (v (g*h)⁻¹ (j (u (g*h) y)))) = R (fun g ↦ l (v g⁻¹ (j (u g y))))) :
  ∀ h y, A (u h y) = v h (A y) := by
  intro h y
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, sub_eq_zero]
  have hleft :
      R (fun g ↦ (l.comp (v h)) (v (g * h)⁻¹ (j (u (g * h) y)))) =
        R (fun g ↦ l (v g⁻¹ (j (u g (u h y))))) := by
    apply congrArg R
    funext g
    have hg : h * (g * h)⁻¹ = g⁻¹ := by simp [mul_inv_rev, ← mul_assoc]
    have huv : u (g * h) y = u g (u h y) := by
      rw [← Module.End.mul_apply, ← map_mul]
    rw [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, hg, huv]
  calc
    l (A (u h y)) = R (fun g ↦ l (v g⁻¹ (j (u g (u h y))))) := ha (u h y) l
    _ = R (fun g ↦ (l.comp (v h)) (v (g * h)⁻¹ (j (u (g * h) y)))) := hleft.symm
    _ = R (fun g ↦ (l.comp (v h)) (v g⁻¹ (j (u g y)))) := hi y (l.comp (v h)) h
    _ = (l.comp (v h)) (A y) := (ha y (l.comp (v h))).symm
    _ = l (v h (A y)) := by rw [LinearMap.comp_apply]

end BMSZ.AC.Rees
