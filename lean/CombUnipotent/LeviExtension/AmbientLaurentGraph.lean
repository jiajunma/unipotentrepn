import CombUnipotent.LeviExtension.AmbientLaurentAction
import CombUnipotent.LeviExtension.AmbientChartComparison
import CombUnipotent.LeviExtension.LaurentCartanImage
import CombUnipotent.LeviExtension.LaurentCartanParameter
import CombUnipotent.LeviExtension.PuncturedFibreRank

/-! # Read the ambient Laurent graph rank at a translated middle representative -/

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
variable {ι C : Type} [Fintype ι] [DecidableEq ι] [CommRing C] [Algebra (MvPolynomial ι ℂ) C]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Read the ambient Laurent graph rank at a translated middle representative -/
theorem ambient_laurent_graph
    (U : Submodule ℂ (End ℂ V)) (hU : Q.p ≤ U)
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    [IsLocalization.Away (matrixChartPolynomial b (matrixChartEntry U none)) C]
    (ψ : C →+* F)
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
    let hm : ∀ a : laurentRing hE s N, ∀ x ∈ M, a.val • x ∈ M :=
      ambient_laurent_action hE s hs hcover hl D hgen
    letI : Module (laurentRing hE s N) ↥M := stableFunctionModule _ M hm
    let γ := laurentCartanAction hE s N U b hs hU
    letI : Module C ↥M := Module.compHom ↥M
      (IsLocalization.Away.lift (S := C) (g := γ.toRingHom)
        (matrixChartPolynomial b (matrixChartEntry U none))
        (laurent_cartan_parameter hE s N U b hs hU))
    let y := regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
      (fun h : H ↦ (r h).conj.toLinearMap) ((1:Ω) ⊗ₜ[ℂ] e₀)
    let X := geometricConjugation s χ
      (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y)
    (∀ z : ℂ, algebraMap F Ω (ψ (algebraMap (MvPolynomial ι ℂ) C
      (MvPolynomial.C z))) = algebraMap ℂ Ω z) →
    algebraMap F Ω (ψ (algebraMap (MvPolynomial ι ℂ) C
      (matrixChartPolynomial b (matrixChartEntry U none)))) = c →
    (∀ l : Dual ℂ (End ℂ V), algebraMap F Ω (ψ (algebraMap (MvPolynomial ι ℂ) C
      (matrixChartPolynomial b (matrixChartEntry U (some l))))) = read l X) →
    puncture_rank ↥M ψ = finrank ℂ (Fibre N e₀) := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  let D : H → End ℂ N := fun h ↦ ρ h⁻¹
  let M := covariantModule hE hl
    (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (D h))
  let hm : ∀ a : laurentRing hE s N, ∀ x ∈ M, a.val • x ∈ M :=
    ambient_laurent_action hE s hs hcover hl D hgen
  letI : Module (laurentRing hE s N) ↥M := stableFunctionModule _ M hm
  let γ := laurentCartanAction hE s N U b hs hU
  letI : Module C ↥M := Module.compHom ↥M
    (IsLocalization.Away.lift (S := C) (g := γ.toRingHom)
      (matrixChartPolynomial b (matrixChartEntry U none))
      (laurent_cartan_parameter hE s N U b hs hU))
  let y := regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
    (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] e₀)
  let X := geometricConjugation s χ
    (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y)
  dsimp only
  intro hℂ hparameter hread
  obtain ⟨hm', hfin⟩ :=
    punctured_fibre_rank (N := N) hE s hs hn c hc₀ e₀ he₀ ξ r hr hcover χ
      hl hc ρ hρ hgen
  have hchart := ambient_chart_comparison U b (laurentSymbol hE s N) (T 1) (T (-1))
    ↥M γ (laurent_cartan_image hE s N U b hs hU)
    (laurent_cartan_parameter hE s N U b hs hU) ψ X c hℂ hparameter hread
  dsimp only at hchart hfin
  exact hchart.trans hfin

end BMSZ.Theory.LeviExtension.CompactBase
