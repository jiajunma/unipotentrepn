import CombUnipotent.AC.OrbitExtension
import CombUnipotent.AC.OrbitElementary

/-! # Subquotients of a small or elementary factor
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {S : ModuleCat.{0} R → Prop}
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A single factor for a filtration along the open orbit. It can be
small or elementary. -/
def single (S : ModuleCat.{0} R → Prop) (X : ModuleCat.{0} R) : Prop :=
  ∀ U : Submodule R X, S (ModuleCat.of R U) ∨ S (ModuleCat.of R (X ⧸ U))

theorem single_sub (hs : subquotients S) (h : single S (ModuleCat.of R M))
    (U : Submodule R M) : single S (ModuleCat.of R U) := by
  intro V
  rcases h (V.map U.subtype) with hv | hq
  · exact Or.inl (iso_member hs
      (Submodule.equivMapOfInjective U.subtype U.subtype_injective V).symm hv)
  · right
    have a := preimage_quotient hs U.subtype (V.map U.subtype) hq
    rwa [Submodule.comap_map_eq_of_injective U.subtype_injective] at a

theorem single_surj (hs : subquotients S) (h : single S (ModuleCat.of R M))
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : single S (ModuleCat.of R N) := by
  intro U
  rcases h (U.comap f) with hu | hq
  · left
    have a := image_member hs (f.domRestrict (U.comap f)) hu
    rwa [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_surjective hf] at a
  · right
    let g := U.mkQ.comp f
    have he : g.ker = U.comap f := by rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rw [← he] at hq
    exact iso_member hs (g.quotKerEquivOfSurjective (U.mkQ_surjective.comp hf)) hq

theorem single_parts (hs : subquotients S) : subquotients (single S) := by
  constructor
  · intro X Y e hx
    exact single_surj hs hx e.toLinearMap e.surjective
  · intro X hx U
    exact ⟨single_sub hs hx U, single_surj hs hx U.mkQ U.mkQ_surjective⟩

end BMSZ.AC.Orbit
