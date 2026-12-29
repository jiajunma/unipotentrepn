import CombUnipotent.AC.OrbitKernels
import CombUnipotent.AC.OrbitKernelImage
import CombUnipotent.AC.OrbitCokernel
import CombUnipotent.AC.OrbitExtension

/-! # Composing maps which are invertible on the open set
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R M N P : Type} [Ring R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P)
variable {D S : ModuleCat.{0} R → Prop}

/-- Kernels and cokernels of the composite lie in the same class. Only
extensions internal to the ambient class enter the proof. -/
theorem away_comp (hd : subquotients D) (hs : subquotients S) (he : extensionsIn D S)
    (hm : D (ModuleCat.of R M)) (hp : D (ModuleCat.of R P))
    (hf : away S f) (hg : away S g) : away S (g.comp f) := by
  constructor
  · let U := (g.comp f).ker
    apply by_image hs he (f.domRestrict U) (sub_member hd hm U)
    · have heq : (f.domRestrict U).ker = f.ker.comap U.subtype := rfl
      rw [heq]
      exact iso_member hs (Submodule.comapSubtypeEquivOfLe (upper_kernel f g).2).symm hf.1
    · rw [LinearMap.range_domRestrict]
      change S (ModuleCat.of R ((g.comp f).ker.map f))
      rw [kernel_image]
      exact smaller hs inf_le_right hg.1
  · apply above_quotient hs he _ g.range (quot_member hd hp _)
    · have b := quot_member hs hf.2 (g.ker.map f.range.mkQ)
      have d := iso_member hs (Submodule.quotientQuotientEquivQuotientSup f.range g.ker) b
      have hker : ((g.comp f).range.mkQ.comp g).ker = f.range ⊔ g.ker := by
        rw [LinearMap.ker_comp, Submodule.ker_mkQ, composite_inverse]
      rw [← hker] at d
      rw [← LinearMap.range_comp]
      exact iso_member hs ((g.comp f).range.mkQ.comp g).quotKerEquivRange d
    · have le : (g.comp f).range ≤ g.range := by
        rintro _ ⟨x, rfl⟩
        exact ⟨f x, rfl⟩
      rw [sup_eq_right.mpr le]
      exact hg.2

end BMSZ.AC.Orbit
