import CombUnipotent.LeviExtension.MatrixVectorRegular
import CombUnipotent.LeviExtension.StableCoefficientOrbit

/-! # Conjugation of a fixed endomorphism is regular by matrix pairing -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular
open scoped TensorProduct

variable {V G Ω : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- Conjugation of a fixed endomorphism is regular by matrix pairing. -/
theorem geometric_conjugation_regular (y : End ℂ V) :
    (fun g : G ↦ (s.rep g).conj.toLinearMap y) ∈ regular (CoverRing.ring s) (End ℂ V) := by
  classical
  let m : End ℂ V →ₗ[ℂ] End ℂ V →ₗ[ℂ] End ℂ V :=
    LinearMap.llcomp ℂ V V V
  have h := MatrixMap.pair m (MatrixMap.matrix s)
    ((MatrixMap.matrix s).inv.post (m y))
  simp only [map_inv] at h
  have hx : MatrixMap s (fun g : G ↦ (s.rep g).conj.toLinearMap y) := by
    convert h using 1
    funext g
    apply LinearMap.ext
    intro v
    simp [m, LinearMap.llcomp, LinearEquiv.conj, LinearMap.comp_apply]
  exact matrix_vector_regular hx

end BMSZ.Theory.LeviExtension.CompactBase
