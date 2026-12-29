import CombUnipotent.AC.OrbitLocalExact

/-! # Additivity of local cokernel length under composition -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open BMSZ.AC.Orbit

variable {R L M N : Type} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (S : Submonoid R)

/-- Extended length of the cokernel at a multiplicative set. -/
def cokernel_length (f : L →ₗ[R] M) : ℕ∞ :=
  Module.length (Localization S) (LocalizedModule S (M ⧸ LinearMap.range f))

/-- The exact sequence for two consecutive maps only requires
injectivity of the second map. -/
theorem cokernel_length_comp (f : L →ₗ[R] M) (g : M →ₗ[R] N)
    (hg : Function.Injective g) :
    cokernel_length S (g.comp f) = cokernel_length S f + cokernel_length S g := by
  let u := (LinearMap.range f).mapQ (LinearMap.range (g.comp f)) g (by
    rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩)
  let v := (LinearMap.range (g.comp f)).mapQ (LinearMap.range g) LinearMap.id
    (LinearMap.range_comp_le_range f g)
  refine localized_length_add S u v ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b,hb⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range (g.comp f))).mp
      (show Submodule.Quotient.mk (g a) = _ from hx)
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,hg hb⟩
  · intro x
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨Submodule.Quotient.mk a,rfl⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨b,rfl⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range g)).mp
        (show Submodule.Quotient.mk a = _ from hx)
      exact ⟨Submodule.Quotient.mk b,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact (Submodule.Quotient.mk_eq_zero (LinearMap.range g)).mpr
        (show g b ∈ LinearMap.range g from ⟨b,rfl⟩)

end BMSZ.Orbit.Eigenflag
