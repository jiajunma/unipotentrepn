import CombUnipotent.LeviExtension.StableUnitEntry
import CombUnipotent.LeviExtension.UnitCoefficientRegular

/-! # The unit target acts stably on the covariant module -/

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
    {H : Subgroup G}

attribute [local instance] coeffModule

/-- The unit target acts stably on the covariant module. -/
theorem unit_coefficient_stable
    (hx : Mixed.OnSlice hE.adapted.space N)
    (D : H → End ℂ N)
    (hl : H ≤ levi s E)
    (hgen : ∀ h : H, ∀ (r : middle Q E ≃ₗ[ℂ] middle Q E),
      (∀ x : middle Q E, (r x : V) = (s.rep h.val) x) →
      ∀ (b : Coordinate (middle Q E)) (n : N),
        D h ((MvPolynomial.X b : Poly (middle Q E)) • n) =
          (MvPolynomial.X (b.comp r.conj.toLinearMap) : Poly (middle Q E)) • D h n) :
    ∀ b : unitRing hE s N, ∀ x ∈ covariantModule hE hl D,
      b.val • x ∈ covariantModule hE hl D := by
  refine stable_unit_entry (covariantModule hE hl D) (unitSymbol hE s N) ?_
  exact unit_coefficient_regular hE s hx D hl hgen

end BMSZ.Theory.LeviExtension.Effective
