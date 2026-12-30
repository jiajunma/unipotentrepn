import CombUnipotent.LeviExtension.MatrixVectorRegular
import CombUnipotent.LeviExtension.StableCoefficientOrbit

/-! # The inverse conjugation matrix polynomial is regular -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open scoped TensorProduct

variable {V G Ω : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- The inverse conjugation matrix polynomial is regular. -/
theorem geometric_conjugation_regular_inverse (y : End ℂ V) :
    (fun g : G ↦ (s.rep g⁻¹).conj.toLinearMap y) ∈ regular (CoverRing.ring s) (End ℂ V) := by
  have h := matrix_vector_regular (s := s)
    (MatrixMap.pair (LinearMap.llcomp ℂ V V V) (MatrixMap.matrix s).inv
      ((MatrixMap.matrix s).post ((LinearMap.llcomp ℂ V V V) y)))
  convert h using 1
  funext g
  apply LinearMap.ext
  intro v
  simp [map_inv, LinearMap.llcomp, LinearEquiv.conj, LinearMap.comp_apply]
  rfl

end BMSZ.Theory.LeviExtension.CompactBase
