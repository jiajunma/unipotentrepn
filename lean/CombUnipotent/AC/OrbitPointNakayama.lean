import Mathlib.RingTheory.Nakayama
import Mathlib.Algebra.Algebra.Tower

/-! # A normalized annihilator by the determinant trick
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {k B : Type} [Field k] [CommRing B] [Algebra k B] (x : B →ₐ[k] k)
    {M : Type} [AddCommGroup M] [Module B M]

theorem point_nakayama [Module.Finite B M]
    (h : (⊤ : Submodule B M) ≤ (RingHom.ker x.toRingHom) • (⊤ : Submodule B M)) :
  ∃ r : B, x r = 1 ∧ ∀ m : M, r • m = 0 := by
  obtain ⟨r, hr, hzero⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      _ _ Module.Finite.fg_top h
  refine ⟨r, ?_, fun m => hzero m (Submodule.mem_top)⟩
  change x (r - 1) = 0 at hr
  rwa [map_sub, map_one, sub_eq_zero] at hr

end BMSZ.AC.Orbit
