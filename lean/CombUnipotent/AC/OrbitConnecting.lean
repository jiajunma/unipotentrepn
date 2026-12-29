import CombUnipotent.AC.OrbitImage
import CombUnipotent.AC.OrbitCokernel

/-! # The shared term in two successive cokernels
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P)
variable {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} R → G}

theorem value_connecting (h : respectsIso v) :
    v (ModuleCat.of R (N ⧸ (f.range ⊔ g.ker))) =
      v (ModuleCat.of R (g.range.map (g.comp f).range.mkQ)) := by
  have a := value_range h ((g.comp f).range.mkQ.comp g)
  rw [LinearMap.ker_comp, Submodule.ker_mkQ,
    composite_inverse] at a
  rw [← LinearMap.range_comp]
  exact a

end BMSZ.AC.Orbit
