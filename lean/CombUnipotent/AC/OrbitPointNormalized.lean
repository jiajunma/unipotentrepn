import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Algebra.Tower

/-! # Recover the point action from normalized denominators
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] (x : B →ₐ[k] k)
    {M : Type} [AddCommGroup M] [Module B M]

theorem point_normalized {N : Type} [AddCommGroup N] [Module k N] (f : M →+ N)
    (hn : ∀ (r : B), x r = 1 → ∀ m : M, f (r • m) = f m)
    (hk : ∀ (a : k) (m : M), f (algebraMap k B a • m) = a • f m) :
  ∀ (b : B) (m : M), f (b • m) = x b • f m := by
  intro b m
  have hr : x (b - algebraMap k B (x b) + 1) = 1 := by
    rw [map_add, map_sub, x.commutes, map_one]
    simp
  have h := hn _ hr m
  rw [add_smul, sub_smul, one_smul, map_add, map_sub] at h
  apply sub_eq_zero.mp
  rw [← hk]
  exact add_right_cancel (h.trans (zero_add (f m)).symm)

end BMSZ.AC.Orbit
