import CombUnipotent.AC.ReesLatticeRelations

/-! # Compact lowering on the enlarged lattice from a span of translates
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open scoped Classical

variable {Y L : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [IsScalarTower ℂ Plane Y] [AddCommGroup L] [Module ℂ L]
    (D : L →ₗ[ℂ] End Plane Y) {P : Submodule Plane Y} (hd : Preserves D P)
variable {G : Type} [Group G] (ρ : G →* End Plane Y) (hr : Stable ρ P)

include hr in
theorem lattice_lower (x : L) (d : End Plane Y)
    (ht : ∀ y, d y ∈ translates ρ y) (hx : ∀ y, D x y = Columns.t • d y) :
    ∃ f : P → P, (∀ y, latticeLie D hd x y = Columns.t • f y) ∧
      ∀ y, f (Columns.s • y) = Columns.s • f y := by
  refine ⟨fun y ↦ ⟨d y.val,projection_stable hr d ht y.val y.prop⟩,?_,?_⟩
  · exact fun y ↦ Subtype.ext (hx y.val)
  · exact fun y ↦ Subtype.ext (map_smul d Columns.s y.val)

end BMSZ.AC.Rees
