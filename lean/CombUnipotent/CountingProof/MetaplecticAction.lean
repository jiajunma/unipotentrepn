import CombUnipotent.CountingProof.MetaplecticCovering
import CombUnipotent.CountingProof.SymplecticProduct

/-! # Projection to the original block homomorphism

Transport the permutation of coordinates to the given space by a
form-preserving map e. The merged element acts by the prescribed
two ordinary blocks. Conversely the full inverse image of that
ordinary block group is obtained this way.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

open BMSZ.Counting.Standard

variable {m n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {Y : ClassicalData .M W}
  {e : V (balanced (m+n)) ≃ₗ[ℂ] W}

def productCoordinates (e : V (balanced (m+n)) ≃ₗ[ℂ] W) :=
  (cut m n).symm.trans e

theorem product_preserves (he : (symplecticSpace (m+n)).Preserves Y e) :
    ((symplecticSpace m).product (symplecticSpace n) (balanced_even m)).Preserves Y
      (productCoordinates e) :=
  ⟨fun x y ↦ (he.1 _ _).trans ((symp_product m n).1 x y),
   fun x ↦ (he.2.1 _).trans (congrArg e ((symp_product m n).2.1 x)), fun h ↦ by cases h⟩

theorem merge_action (he : (symplecticSpace (m+n)).Preserves Y e) (x : Mp m × Mp n) :
    original e (mpSum m n x) =
      (blockHom _ (ClassicalData.blocks (product_preserves he))
        (standardProjection m x.1, standardProjection n x.2)).val := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨⟨u, w⟩, rfl⟩ := (productCoordinates e).surjective v
  rw [blockHom_apply]
  change original e (mpSum m n x) (e ((cut m n).symm (u, w))) = _
  rw [original_apply]
  exact congrArg e (sympSum_apply x.1.point x.2.point u w)

theorem merge_original_range (he : (symplecticSpace (m+n)).Preserves Y e)
    (x : Mp (m+n)) :
    x ∈ (mpSum m n).range ↔
      ∃ g : (symplecticSpace m).group, ∃ h : (symplecticSpace n).group,
        original e x = (blockHom _ (ClassicalData.blocks (product_preserves he)) (g, h)).val := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, _, merge_action he y⟩
  · rintro ⟨g, h, hx⟩
    obtain ⟨u, rfl⟩ := standard_onto m g
    obtain ⟨v, rfl⟩ := standard_onto n h
    have hxy := hx.trans (merge_action he (u, v)).symm
    rcases (fiber_iff (original_kernel e) _ _).mp hxy with rfl | hx'
    · exact ⟨(u, v), rfl⟩
    · refine ⟨(centralSign (symp m), 1) * (u, v), ?_⟩
      rw [map_mul, merge_first_sign, hx']

end BMSZ.Counting.Metaplectic
