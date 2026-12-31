import CombUnipotent.LeviExtension.LeviRing
import CombUnipotent.LeviExtension.LeviMiddleRegular
import CombUnipotent.LeviExtension.GeometricConjugationRead
import CombUnipotent.Orbit.Eigenflag.PrincipalOpen

/-! # The Levi ring is finitely generated as a ℂ-algebra -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.Orbit.Eigenflag
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment
open scoped TensorProduct

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}
    {Y σ : Type} [AddCommGroup Y] [Module ℂ Y]

/-- The Levi ring is finitely generated as a ℂ-algebra. -/
theorem compact_pencil_finite : Algebra.FiniteType ℂ (leviRing s H) := by
  unfold leviRing
  exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

end BMSZ.Theory.LeviExtension.CompactBase
