import CombUnipotent.LeviExtension.StableUnitRegular
import CombUnipotent.LeviExtension.StableUnitEvaluation
import CombUnipotent.LeviExtension.CovariantModule

/-! # Unit symbol entries preserve the covariant module -/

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

/-- Unit symbol entries preserve the covariant module. -/
theorem unit_coefficient_regular
    (hx : Mixed.OnSlice hE.adapted.space N)
    (D : H → End ℂ N)
    (hl : H ≤ levi s E)
    (hgen : ∀ h : H, ∀ (r : middle Q E ≃ₗ[ℂ] middle Q E),
      (∀ x : middle Q E, (r x : V) = (s.rep h.val) x) →
      ∀ (b : Coordinate (middle Q E)) (n : N),
        D h ((MvPolynomial.X b : Poly (middle Q E)) • n) =
          (MvPolynomial.X (b.comp r.conj.toLinearMap) : Poly (middle Q E)) • D h n) :
    ∀ l : Coordinate V, ∀ f ∈ covariantModule hE hl D,
      (fun g ↦ read l (unitSymbol hE s N g)) • f ∈ covariantModule hE hl D := by
  classical
  intro l f hf
  have hfreg : f ∈ regular (CoverRing.ring s) N := hf.1
  have hfcov : ∀ g : G, ∀ h : H, f (g * h.val) = D h (f g) := hf.2
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  refine ⟨?_, ?_⟩
  · change (fun g ↦ read l (unitSymbol hE s N g) • f g) ∈
      regular (CoverRing.ring s) N
    exact stable_unit_regular hE s (projection (Poly (middle Q E)) N) 1 l f hfreg
  · intro g h
    simpa using (stable_unit_evaluation hE s hx D hl hgen l f hfcov g h)

end BMSZ.Theory.LeviExtension.Effective
