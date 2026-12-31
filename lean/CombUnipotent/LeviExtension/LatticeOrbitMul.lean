import CombUnipotent.LeviExtension.CovariantTranslateRegular
import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.CompactMotionProduct

/-! # Translation composes with reversed group multiplication -/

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

/-- Translation composes with reversed group multiplication. -/
theorem lattice_orbit_mul : ∀ g h : G, ∀ x : covariantModule hE hl D, covariantTranslate hE hs hl D g (covariantTranslate hE hs hl D h x) = covariantTranslate hE hs hl D (h * g) x := by
  intro g h x
  apply Subtype.ext
  funext k
  change x.val (h * (g * k)) = x.val ((h * g) * k)
  exact congrArg x.val (mul_assoc h g k).symm

end BMSZ.Theory.LeviExtension.Effective
