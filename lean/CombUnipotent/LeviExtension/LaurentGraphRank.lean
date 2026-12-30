import CombUnipotent.LeviExtension.PuncturedFibreRank
import CombUnipotent.LeviExtension.TotalPunctureRank
import CombUnipotent.Orbit.Eigenflag.PunctureRank

/-! # Read the graph summand at a translated middle representative -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC BMSZ.Orbit.Eigenflag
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

variable {F : Type} [Field F] [Algebra F Ω]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Read the graph summand at a translated middle representative -/
theorem laurent_graph_rank
    (ψ : laurentRing hE s N →+* F)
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
        letI : Module (laurentRing hE s N) ↥M := stableFunctionModule _ M hm
        (∀ z : ℂ, algebraMap F Ω (ψ (algebraMap ℂ (laurentRing hE s N) z)) = algebraMap ℂ Ω z) →
        algebraMap F Ω (ψ (totalCoefficient (laurentSymbol hE s N) (T 1) (T (-1)) none)) = c →
        (∀ l : Dual ℂ (End ℂ V), algebraMap F Ω
          (ψ (totalCoefficient (laurentSymbol hE s N) (T 1) (T (-1)) (some l))) = read l X) →
        puncture_rank ↥M ψ = finrank ℂ (Fibre N e₀) := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  let D : H → End ℂ N := fun h ↦ ρ h⁻¹
  let M := covariantModule hE hl
    (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
  let y := regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
    (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] e₀)
  dsimp only
  obtain ⟨hm, hrank⟩ := punctured_fibre_rank (N := N) hE s hs hn c hc₀ e₀ he₀ ξ r hr
    hcover χ hl hc ρ hρ hgen
  refine ⟨hm, ?_⟩
  intro hℂ ht hx
  letI : Module (laurentRing hE s N) ↥M := stableFunctionModule _ M hm
  let X := geometricConjugation s χ
    (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y)
  have hcd : (T 1 : punctured (Poly (middle Q E)) N) * T (-1) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  exact (total_puncture_rank (laurentSymbol hE s N) (T 1) (T (-1)) ↥M hcd ψ X c
    hℂ ht hx).trans hrank

end BMSZ.Theory.LeviExtension.CompactBase
