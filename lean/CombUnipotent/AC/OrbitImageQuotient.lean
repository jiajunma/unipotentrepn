import CombUnipotent.AC.OrbitExtension

/-! # A quotient inside one submodule as an image in the other quotient
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M] (U V : Submodule R M)

theorem cross_quotient :
  Nonempty ((U ⧸ V.comap U.subtype) ≃ₗ[R] ↥(U.map V.mkQ)) := by
  have hker : (V.mkQ.domRestrict U).ker = V.comap U.subtype := by
    change LinearMap.ker (V.mkQ.comp U.subtype) = V.comap U.subtype
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have h : Nonempty ((U ⧸ (V.mkQ.domRestrict U).ker) ≃ₗ[R] ↥(V.mkQ.domRestrict U).range) :=
    ⟨(V.mkQ.domRestrict U).quotKerEquivRange⟩
  rw [hker, LinearMap.range_domRestrict] at h
  exact h

end BMSZ.AC.Orbit
