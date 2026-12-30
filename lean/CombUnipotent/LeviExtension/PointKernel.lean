import CombUnipotent.LeviExtension.PointPolynomial
import CombUnipotent.LeviExtension.PointRows
import CombUnipotent.LeviExtension.PointMap
import CombUnipotent.LeviExtension.PointCoefficientZero
import CombUnipotent.LeviExtension.PointReconstruction
import CombUnipotent.LeviExtension.PointRelationsVanish

/-! # Detecting the symbol point on split compact blocks -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactLift
open Module Columns

variable {Y W : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y]
    [IsScalarTower ℂ Plane Y] [AddCommGroup W] [Module ℂ W]
    {J : Type} {ι : J → Type}
    {π : ∀ j, Y →ₗ[Plane] (ι j → Plane)} {b : ∀ j, (ι j → Plane) →ₗ[Plane] Y}

omit [Module ℂ Y] [IsScalarTower ℂ Plane Y] in
/-- A whole vector belongs to the two relations precisely when all its
coordinates vanish at the unit symbol point. -/
theorem point_rows_iff (hS : ∀ y, ∃ S : Finset J, ∑ j ∈ S, b j (π j y) = y) (y : Y) :
    y ∈ pointRelations Y ↔ ∀ j i, MvPolynomial.eval ![0,1] (π j y i) = 0 := by
  refine ⟨fun h j ↦ point_coefficient_zero (π j) h,fun h ↦ ?_⟩
  refine point_reconstruction π b hS y fun j ↦ point_map (b j) (point_rows (π j y) ?_)
  intro i
  obtain ⟨u,v,e⟩ := point_polynomial (π j y i)
  rw [h j i,map_zero,zero_add] at e
  exact ⟨u,v,e⟩

/-- It suffices to have coordinate readings on the image. No choice
of section or basis in the codomain is required. -/
theorem point_kernel (σ : Y →ₗ[ℂ] W)
    (hS : ∀ y, ∃ S : Finset J, ∑ j ∈ S, b j (π j y) = y)
    (ht : ∀ y, σ (t • y) = 0) (hs : ∀ y, σ (s • y) = σ y)
    (c : ∀ j, W →ₗ[ℂ] (ι j → ℂ))
    (hc : ∀ j y i, c j (σ y) i = MvPolynomial.eval ![0,1] (π j y i)) :
    σ.ker = (pointRelations Y).restrictScalars ℂ := by
  ext y
  change σ y = 0 ↔ y ∈ pointRelations Y
  refine ⟨fun hy ↦ (point_rows_iff hS y).mpr ?_,point_relations_vanish σ ht hs⟩
  intro j i
  rw [← hc,hy,map_zero,Pi.zero_apply]

end BMSZ.Theory.LeviExtension.CompactLift
