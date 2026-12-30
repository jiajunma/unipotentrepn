import CombUnipotent.LeviExtension.LeviFibreRank
import CombUnipotent.LeviExtension.MiddleTensorFibre
import CombUnipotent.LeviExtension.RegularOperatorInverse
import CombUnipotent.LeviExtension.RegularPointApply

/-! # The middle tensor fibre rank equals the complex fibre rank -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open scoped TensorProduct
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] {Q : ClassicalSpace V} {E : Submodule ℂ V}
    {s : Cover G Q} {H : Subgroup G}
    {Ω : Type} [Field Ω] [Algebra ℂ Ω]
    {N : Type} [AddCommGroup N] [Module ℂ N]
    [Module (Poly (middle Q E)) N] [IsScalarTower ℂ (Poly (middle Q E)) N]


/-- The middle tensor fibre rank equals the complex fibre rank. -/
theorem levi_middle_rank
    (hE : Isotropic Q E)
    (hs : ClassicalCover s)
    (hl : H ≤ levi s E)
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (ρ : H →* End ℂ N)
    (hρ : ∀ n, (fun h ↦ ρ h n) ∈ regular (leviRing s H) N)
    (hgen : ∀ h : H, ∀ (b : Coordinate (middle Q E)) (n : N),
      ρ h⁻¹ ((MvPolynomial.X b : Poly (middle Q E)) • n) =
        (MvPolynomial.X (b.comp (r h).conj.toLinearMap) : Poly (middle Q E)) • ρ h⁻¹ n)
    (ξ : leviRing s H →ₐ[ℂ] Ω)
    (e : End ℂ (middle Q E)) :
    let y :=
      regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
        (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] e)
    letI : Algebra (Poly (middle Q E)) Ω :=
      (MvPolynomial.aeval (fun b : Coordinate (middle Q E) ↦ read b y)).toRingHom.toAlgebra
    finrank Ω (Ω ⊗[Poly (middle Q E)] N) = finrank ℂ (Fibre N e) := by
  let y := regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
    (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] e)
  letI : Algebra (Poly (middle Q E)) Ω :=
    (MvPolynomial.aeval (fun b : Coordinate (middle Q E) ↦ read b y)).toRingHom.toAlgebra
  change finrank Ω (Ω ⊗[Poly (middle Q E)] N) = finrank ℂ (Fibre N e)
  obtain ⟨E_y, -⟩ := middle_tensor_fibre N y
  exact E_y.symm.finrank_eq.trans (levi_fibre_rank hE hs hl r hr ρ hρ hgen ξ e)

end BMSZ.Theory.LeviExtension.CompactBase
