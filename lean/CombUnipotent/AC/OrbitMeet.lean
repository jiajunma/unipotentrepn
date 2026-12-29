import CombUnipotent.AC.OrbitExtension

/-! # The common intersection in either submodule
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M] (U V : Submodule R M)

theorem intersection_swap :
  Nonempty (V.comap U.subtype ≃ₗ[R] U.comap V.subtype) := by
  exact ⟨{
    toFun := fun x => ⟨⟨x.1.1, x.2⟩, x.1.2⟩
    invFun := fun y => ⟨⟨y.1.1, y.2⟩, y.1.2⟩
    left_inv := fun x => Subtype.ext (Subtype.ext rfl)
    right_inv := fun y => Subtype.ext (Subtype.ext rfl)
    map_add' := fun x y => rfl
    map_smul' := fun c x => rfl
  }⟩

end BMSZ.AC.Orbit
