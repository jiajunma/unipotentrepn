import CombUnipotent.LeviExtension.PuncturedFibre
import CombUnipotent.LeviExtension.LeviPointNilpotent
import CombUnipotent.LeviExtension.LeviMiddleRegular
import CombUnipotent.LeviExtension.LeviMiddleRank
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.RegularOperator
import CombUnipotent.LeviExtension.RegularPointMap
import CombUnipotent.LeviExtension.LaurentCoefficientsComplex
import CombUnipotent.LeviExtension.TotalCoefficient
import CombUnipotent.LeviExtension.TotalValue

/-! # Compute the punctured tensor rank at a translated middle representative -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Compute the punctured tensor rank at a translated middle representative -/
theorem punctured_fibre_rank
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (c : Ω) (hc₀ : c ≠ 0)
    (e₀ : End ℂ (middle Q E)) (he₀ : IsNilpotent e₀)
    (ξ : leviRing s H →ₐ[ℂ] Ω)
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (hcover : ClassicalCover s)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω)
    (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ N)
    (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) N)
    (hgen : ∀ h : H, ∀ (r : middle Q E ≃ₗ[ℂ] middle Q E),
      (∀ x : middle Q E, (r x : V) = (s.rep h.val) x) →
      ∀ (b : Coordinate (middle Q E)) (n : N),
        ρ h⁻¹ ((MvPolynomial.X b : Poly (middle Q E)) • n) =
          (MvPolynomial.X (b.comp r.conj.toLinearMap) : Poly (middle Q E)) • ρ h⁻¹ n) :
    letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N := (Module.isTorsionBySet_annihilator _ _).isScalarTower
    let D : H → End ℂ N := fun h ↦ ρ h⁻¹
    let M := covariantModule hE hl
      (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
    let y := regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
      (fun h : H ↦ (r h).conj.toLinearMap) ((1:Ω) ⊗ₜ[ℂ] e₀)
    ∃ hm : ∀ b : laurentRing hE s N, ∀ x ∈ M, b.val • x ∈ M,
        let X := geometricConjugation s χ
          (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y)
        let R := MvPolynomial (Option (Dual ℂ (End ℂ V))) ℂ
        letI : Module (laurentRing hE s N) ↥M := stableFunctionModule _ M hm
        letI : Module R ↥M := Module.compHom ↥M
          (MvPolynomial.aeval (totalCoefficient (laurentSymbol hE s N) (T 1) (T (-1)))).toRingHom
        letI : Algebra R Ω := (MvPolynomial.aeval (totalValue X c)).toRingHom.toAlgebra
        finrank Ω (Ω ⊗[R] ↥M) = finrank ℂ (Fibre N e₀) := by
  let y : Ω ⊗[ℂ] End ℂ (middle Q E) :=
    regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
      (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] e₀)
  have hy : IsNilpotent y :=
    levi_point_nilpotent ξ r e₀ he₀
      (levi_middle_regular hE hl r hr e₀)
  have hpf := punctured_fibre hE s hs hn c hc₀ y hy hcover χ hl hc ρ hρ hgen
  dsimp only at hpf ⊢
  obtain ⟨J, hJand⟩ := hpf
  obtain ⟨_, hhm⟩ := hJand
  obtain ⟨hm, heT⟩ := hhm
  obtain ⟨e, hp⟩ := heT
  refine ⟨hm, ?_⟩
  exact e.finrank_eq.trans
    (levi_middle_rank hE hcover hl r hr ρ hρ
      (fun h ↦ hgen h (r h) (hr h)) ξ e₀)

end BMSZ.Theory.LeviExtension.CompactBase
