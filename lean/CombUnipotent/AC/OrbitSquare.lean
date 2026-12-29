import CombUnipotent.AC.ReesKernel
import Mathlib.LinearAlgebra.Prod

/-! # The common map on a fibre product
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] P) (g : N →ₗ[R] P)

theorem square :
  f.comp ((LinearMap.fst R M N).domRestrict (f.coprod (-g)).ker) =
    g.comp ((LinearMap.snd R M N).domRestrict (f.coprod (-g)).ker) := by
  apply LinearMap.ext
  intro x
  have hk : (f.coprod (-g)) x.val = 0 := LinearMap.mem_ker.mp x.property
  have h : f x.val.1 - g x.val.2 = 0 := by
    rw [sub_eq_add_neg]
    exact hk
  exact sub_eq_zero.mp h

end BMSZ.AC.Orbit
