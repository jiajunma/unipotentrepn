import CombUnipotent.LeviExtension.OrbitChartLinear
import CombUnipotent.LeviExtension.OrbitChartImage
import CombUnipotent.LeviExtension.GeometricConjugationRead

/-! # The unit equivalence satisfies both complexK conditions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}
    {Y σ : Type} [AddCommGroup Y] [Module ℂ Y] [Finite σ]
    (e : Y ≃ₗ[ℂ] (σ → ℂ)) (d : Y →ₗ[ℂ] End ℂ V)

/-- The unit equivalence satisfies both complexK conditions. -/
theorem compact_motion_point {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}
    {Y σ : Type} [AddCommGroup Y] [Module ℂ Y] [Finite σ]
    (e : Y ≃ₗ[ℂ] (σ → ℂ)) (d : Y →ₗ[ℂ] End ℂ V)
    (hd : ∀ y, d y ∈ Q.k) (y : Y)
    (hu : IsUnit (BMSZ.Orbit.Eigenflag.motion d y))
    (hf : ∀ v w, Q.B (BMSZ.Orbit.Eigenflag.motion d y v) (BMSZ.Orbit.Eigenflag.motion d y w) = Q.B v w) :
    unit_equiv hu ∈ Q.complexK := by
  rw [Q.mem_complexK]
  constructor
  · intro v w
    exact hf v w
  · intro x
    have hx := DFunLike.congr_fun (orbit_chart_linear d Q hd y) x
    change Q.S (BMSZ.Orbit.Eigenflag.motion d y x) =
      BMSZ.Orbit.Eigenflag.motion d y (Q.S x) at hx
    exact hx

end BMSZ.Theory.LeviExtension.CompactBase
