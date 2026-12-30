import CombUnipotent.LeviExtension.EffectiveOrbit

/-! # Forward conjugation coordinates belong to the cover scalar ring -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

open Analysis.SectionTen.Moment OrbitFibre
open scoped TensorProduct
variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    (s : Cover G Q) {H : Subgroup G}
    {S : Type} [CommRing S] [Algebra ℂ S]

/-- Forward conjugation coordinates belong to the cover scalar ring. -/
theorem stable_coefficient_orbit (l : Coordinate V) (y : End ℂ V) :
    (fun g ↦ l (((s.rep g).conjAlgEquiv ℂ) y)) ∈ CoverRing.ring s := by
  apply matrix_regular
  let m : End ℂ V →ₗ[ℂ] End ℂ V →ₗ[ℂ] End ℂ V := LinearMap.llcomp ℂ V V V
  have h := (MatrixMap.pair m (MatrixMap.matrix s) ((MatrixMap.matrix s).inv.post (m y))).post l
  simp only [map_inv] at h
  exact h

end BMSZ.Theory.LeviExtension.CompactBase
