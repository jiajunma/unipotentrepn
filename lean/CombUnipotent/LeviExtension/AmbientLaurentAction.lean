import CombUnipotent.LeviExtension.LaurentCovariantCoefficients
import CombUnipotent.LeviExtension.LaurentCovariantStable
import CombUnipotent.LeviExtension.UnitCoefficientStable

/-! # Laurent-ring stability follows from unit-coefficient stability and coefficient stability -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Laurent-ring stability follows from unit-coefficient stability and coefficient stability. -/
theorem ambient_laurent_action
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hcover : ClassicalCover s)
    (hl : H ≤ levi s E)
    (D : H → End ℂ N)
    (hgen : ∀ h : H, ∀ (r : middle Q E ≃ₗ[ℂ] middle Q E),
      (∀ x : middle Q E, (r x : V) = (s.rep h.val) x) →
      ∀ (b : Coordinate (middle Q E)) (n : N),
        D h ((MvPolynomial.X b : Poly (middle Q E)) • n) =
          (MvPolynomial.X (b.comp r.conj.toLinearMap) : Poly (middle Q E)) • D h n) :
    letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
      (Module.isTorsionBySet_annihilator _ _).isScalarTower
    let M := covariantModule hE hl
      (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
    ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  let M := covariantModule hE hl
    (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
  change ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M
  let F := covariantModule hE hl D
  have hF : ∀ b : unitRing hE s N, ∀ x ∈ F, b.val • x ∈ F :=
    unit_coefficient_stable hE s hs D hl hgen
  obtain ⟨J, hJglobal, hJ⟩ :=
    laurent_covariant_coefficients hE s hl D
  exact laurent_covariant_stable hE s F M J hJ hs hcover hF

end BMSZ.Theory.LeviExtension.CompactBase
