import CombUnipotent.LeviExtension.WittSpecializeGrading
import CombUnipotent.LeviExtension.EffectiveUnit

/-! # The unit symbol imposes the split grading on the entire fibre -/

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

/-- The unit symbol imposes the split grading on the entire fibre. -/
theorem witt_unit_relations
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E)) (hy : IsNilpotent y)
    (M : Type) [AddCommGroup M] [Module Ω M] [Module (unitRing hE s N) M]
    [Module ℂ M] [IsScalarTower ℂ Ω M] [IsScalarTower ℂ (unitRing hE s N) M]
    (l : Coordinate V) (m : M) :
    (gradingCoefficient hE s hs hn (projection _ N) (projection_zero _ N)
        (c := 1) (d := 1) (one_mul _) l • m) -
      (read l ((1 : Ω) ⊗ₜ[ℂ] grading hE) • m) ∈
      totalFibreRelations (unitSymbol hE s N) 1 1
        (((1 : Ω) ⊗ₜ[ℂ] grading hE) + ((middleLift hE).lTensor Ω y)) 1 M := by
  simpa only [one_smul] using
    (witt_specialize_grading hE s hs hn (projection _ N) (projection_zero _ N)
      (c := 1) (d := 1) (c₀ := 1) (d₀ := 1) (one_mul _) (one_mul _)
      y hy M l m)

end BMSZ.Theory.LeviExtension.Effective
