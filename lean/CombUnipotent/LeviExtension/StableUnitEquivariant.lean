import CombUnipotent.LeviExtension.EffectiveUnit
import CombUnipotent.LeviExtension.WittMiddleCoordinate
import CombUnipotent.LeviExtension.WittMiddleRestriction

/-! # Restricted middle polynomial generators are D-equivariant -/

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

/-- Restricted middle polynomial generators are D-equivariant. -/
theorem stable_unit_equivariant
    (D : H → End ℂ N) (hl : H ≤ levi s E)
    (hgen : ∀ h : H, ∀ (r : middle Q E ≃ₗ[ℂ] middle Q E),
      (∀ x : middle Q E, (r x : V) = (s.rep h.val) x) →
      ∀ (b : Coordinate (middle Q E)) (n : N),
        D h ((MvPolynomial.X b : Poly (middle Q E)) • n) =
          (MvPolynomial.X (b.comp r.conj.toLinearMap) : Poly (middle Q E)) • D h n) :
    ∀ h : H, ∀ (m : Coordinate V) (n : N),
      D h ((MvPolynomial.X (m.comp (middleLift hE)) : Poly (middle Q E)) • n) =
        (MvPolynomial.X ((m.comp (s.rep h.val).conj.toLinearMap).comp (middleLift hE)) :
          Poly (middle Q E)) • D h n := by
  intro h m n
  have hk : h.val ∈ levi s E := hl h.property
  obtain ⟨r, hr⟩ := witt_middle_restriction (s := s) h.val hk
  have hg : s.rep h.val ∈ Q.complexK := s.compact h.val
  have he : E.map (s.rep h.val).toLinearMap = E := hk
  have hW :
      (m.comp (s.rep h.val).conj.toLinearMap).comp (middleLift hE) =
        (m.comp (middleLift hE)).comp r.conj.toLinearMap :=
    witt_middle_coordinate (hE := hE) (s.rep h.val) hg he r hr m
  rw [hW]
  exact hgen h r hr (m.comp (middleLift hE)) n

end BMSZ.Theory.LeviExtension.Effective
