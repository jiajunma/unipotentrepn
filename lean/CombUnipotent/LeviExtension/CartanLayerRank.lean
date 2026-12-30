import CombUnipotent.LeviExtension.AmbientLaurentGraph
import CombUnipotent.LeviExtension.ChartSeriesLift
import CombUnipotent.LeviExtension.ChartSeriesTime
import CombUnipotent.LeviExtension.ChartSeriesEquality

/-! # Compute the rank of the fixed Laurent module at a graph of the Cartan quotient from the geometric identity for its reconstructed matrix -/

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

variable (α : Type) [Finite α] {B J : Type} [CommRing B]
    [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
variable {ι C : Type} [Fintype ι] [DecidableEq ι] [CommRing C] [Algebra (MvPolynomial ι ℂ) C]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Compute the rank of the fixed Laurent module at a graph of the Cartan quotient from the geometric identity for its reconstructed matrix. -/
theorem cartan_layer_rank
    (U : Submodule ℂ (End ℂ V)) (hU : Q.p ≤ U)
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    [IsLocalization.Away (matrixChartPolynomial b (matrixChartEntry U none)) C]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra (MvPolynomial ι ℂ) (B ⧸ I)]
    (hj : I ≤ RingHom.ker v)
    (g : MvPowerSeries (Option α) ℂ →+* B) (hg : common_section v g)
    (hℂ : ∀ z : ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (MvPolynomial.C z) =
      Ideal.Quotient.mk I (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) z)))
    (ht : algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (matrixChartPolynomial b (matrixChartEntry U none)) =
      Ideal.Quotient.mk I (g (MvPowerSeries.X none)))
    (i : J) (ψ : C →+* FractionRing (MvPowerSeries Unit ℂ))
    (hψ : ∀ p : MvPolynomial ι ℂ, ψ (algebraMap (MvPolynomial ι ℂ) C p) =
      transverse_series α ((Ideal.Quotient.lift I v (fun _ h ↦ hj h))
        (algebraMap (MvPolynomial ι ℂ) (B ⧸ I) p) i))
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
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
    let c : Ω := algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
      (transverse_series α (MvPowerSeries.X none))
    let y := regularOperator (regularPointMap ξ (End ℂ (middle Q E)))
      (fun h : H ↦ (r h).conj.toLinearMap) ((1:Ω) ⊗ₜ[ℂ] e₀)
    let X := geometricConjugation s χ
      (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y)
    chartSeriesPoint α U b (Ω := Ω) v I hj i = X →
    puncture_rank ↥M ψ = finrank ℂ (Fibre N e₀) := by
  dsimp only
  intro hX
  have hc₀ :
      algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
          (transverse_series α (MvPowerSeries.X none)) ≠ 0 := by
    intro h
    apply (transverse_series_values α).1
    apply (algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω).injective
    simpa using h
  exact ambient_laurent_graph (N := N) hE s U hU b ψ hs hn
    (algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
      (transverse_series α (MvPowerSeries.X none))) hc₀ e₀ he₀ ξ r hr hcover χ hl hc
    ρ hρ hgen
    (chart_series_lift α (Ω := Ω) v I hj i g ψ hg hℂ hψ)
    (chart_series_time α U b (Ω := Ω) v I hj i g ψ hg ht hψ)
    ((chart_series_equality α U b (Ω := Ω) v I hj i g ψ hg hℂ hψ _).mp hX)

end BMSZ.Theory.LeviExtension.CompactBase
