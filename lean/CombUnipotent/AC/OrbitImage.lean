import CombUnipotent.AC.OrbitReading

/-! # Additive readings on images
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {G : Type*} [AddCommGroup G] {S : ModuleCat.{0} R → Prop}
    {v : ModuleCat.{0} R → G}
variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem iso_value (h : respectsIso v) (e : M ≃ₗ[R] N) :
    v (ModuleCat.of R M) = v (ModuleCat.of R N) :=
  h (X := ModuleCat.of R M) (Y := ModuleCat.of R N) e

theorem value_range (h : respectsIso v) (f : M →ₗ[R] N) :
    v (ModuleCat.of R (M ⧸ f.ker)) = v (ModuleCat.of R f.range) :=
  iso_value h f.quotKerEquivRange

theorem value_image (h : additive S v) (f : M →ₗ[R] N) (U : Submodule R M)
    (hu : S (ModuleCat.of R U)) :
    v (ModuleCat.of R U) =
      v (ModuleCat.of R (U ⊓ f.ker : Submodule R M)) + v (ModuleCat.of R (U.map f)) := by
  have he : (f.domRestrict U).ker = (U ⊓ f.ker).comap U.subtype := by
    ext x
    exact ⟨fun hx ↦ ⟨x.prop, hx⟩, fun hx ↦ hx.2⟩
  have a := h.2 (ModuleCat.of R U) hu (f.domRestrict U).ker
  have b := value_range h.1 (f.domRestrict U)
  rw [LinearMap.range_domRestrict] at b
  refine a.trans (congrArg₂ (· + ·) ?_ b)
  change v (ModuleCat.of R (f.domRestrict U).ker) = _
  rw [he]
  exact iso_value h.1 (Submodule.comapSubtypeEquivOfLe inf_le_left)

end BMSZ.AC.Orbit
