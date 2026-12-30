import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Evaluate a linear coordinate on the split total matrix -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]

/-- Evaluate a linear coordinate on the split total matrix. -/
theorem witt_scalar_point (c₀ : Ω) (y : Ω ⊗[ℂ] End ℂ (middle Q E)) (l : Coordinate V) :
    read l (c₀ • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) =
      c₀ * algebraMap ℂ Ω (l (grading hE)) + read (l.comp (middleLift hE)) y := by
  rw [map_add, read_smul, read_pure, read_map]
  rw [← Algebra.algebraMap_eq_smul_one]

end BMSZ.Theory.LeviExtension.Effective
