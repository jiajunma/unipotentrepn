import CombUnipotent.LeviExtension.CovariantTranslateRegular
import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.CompactMotionProduct

/-! # The translated values span a finite-dimensional complex space -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct Pointwise

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC BMSZ.Orbit.Eigenflag
open BMSZ Levi SYD BMSZ.Analysis
open ClassicalSpace ClassicalSpace.PolarOrbit BMSZ.Theory.LeviExtension.CompactBase
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {H : Subgroup G} {U : Type} [AddCommGroup U] [Module ℂ U]
    (hs : ClassicalCover s) (hl : H ≤ levi s E) (D : H → End ℂ U)

/-- The translated values span a finite-dimensional complex space. -/
theorem lattice_orbit_finite (x : covariantModule hE hl D) : Module.Finite ℂ (Submodule.span ℂ (Set.range fun g : G ↦ covariantTranslate hE hs hl D g x)) := by
  exact regular_finite_values (covariant_translate_regular hE hs hl D x)

end BMSZ.Theory.LeviExtension.Effective
