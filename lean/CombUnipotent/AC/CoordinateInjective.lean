import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Injectivity after extension from a submodule -/

namespace BMSZ.AC.Saturation
open Module

theorem injective_extension {P N M ι : Type} [CommRing P] [AddCommGroup N] [Module P N]
    [AddCommGroup M] [Module P M]
    (i : N →ₗ[P] M) (j : N →ₗ[P] (ι → P))
    (hj : Function.Injective j) (f : P)
    (hf : Function.Injective fun x : M ↦ f • x)
    (h : ∀ x : M, ∃ (n : ℕ) (a : N), i a = f^n • x)
    (F : M →ₗ[P] (ι → P)) (he : ∀ a, F (i a) = j a) :
  Function.Injective F :=
  by
    have hker (x : M) (hx : F x = 0) : x = 0 := by
      obtain ⟨n, a, ha⟩ := h x
      have hja : j a = 0 := by rw [← he, ha, map_smul, hx, smul_zero]
      have ha0 : a = 0 := hj (hja.trans (map_zero j).symm)
      have hfx : f ^ n • x = 0 := by rw [← ha, ha0, map_zero]
      have hcancel : ∀ k : ℕ, f ^ k • x = 0 → x = 0 := by
        intro k
        induction k with
        | zero => intro hk; simpa using hk
        | succ k ih =>
          intro hk
          apply ih
          apply hf
          change f • (f ^ k • x) = f • (0 : M)
          rw [← mul_smul, ← pow_succ', hk, smul_zero]
      exact hcancel n hfx
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    rw [map_sub, hxy, sub_self]

end BMSZ.AC.Saturation
