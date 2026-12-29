import CombUnipotent.LeviExtension.EffectiveCoordinates
import CombUnipotent.LeviExtension.SymbolCoordinates

/-! # From the matrix entries at one to finite generation by the scaled operators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct


open Columns CompactLift
variable {G S X U Y Z : Type} [CommRing S] [Algebra ℂ S] [AddCommGroup X] [Module ℂ X]
  [FiniteDimensional ℂ X] [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
  [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
  [AddCommGroup Z] [Module ℂ Z] (u : G → S ⊗[ℂ] X)
  (F : Submodule (target u 1 1) (G → U)) (D : Z →ₗ[ℂ] End Plane Y)

/-- Compare with the operator module of the two-parameter family. Only
the symbol at the point and the two point relations are needed. -/
theorem point_finite_of_entries (σ : Y →ₗ[ℂ] F) (hs : Function.Surjective σ)
    (hk : σ.ker = (pointRelations Y).restrictScalars ℂ)
    (he : ∀ l : Dual ℂ X, ∃ z, ∀ y k, (σ (D z y)).val k = read l (u k) • (σ y).val k)
    (hf : Module.Finite (target u 1 1) F) :
    Module.Finite (part D) (symbolPoint D) := by
  let := Module.compHom F (unitMap u).toRingHom
  have := pullback_tower (unitMap u) F
  refine finite_of_polynomial (I := Dual ℂ X) D σ ?_ hs hk (unitMap_finite (Z := F) u hf)
  intro l
  obtain ⟨z,hz⟩ := he l
  refine ⟨z,fun y ↦ Subtype.ext ?_⟩
  change (σ (D z y)).val = (unitMap u (MvPolynomial.X l)).val • (σ y).val
  rw [unitMap_entry]
  exact funext (hz y)

end BMSZ.Theory.LeviExtension.Effective
