import CombUnipotent.LeviExtension.CartanLayerSum
import CombUnipotent.LeviExtension.LaurentCartanAlgebra
import CombUnipotent.Orbit.Eigenflag.CartanGraphLength

/-! # Compare the sum of the central orbit layer ranks with the sum of the complex middle fibre dimensions by the actual Cartan graph length theorem -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct Pointwise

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
/-- Compare the sum of the central orbit layer ranks with the sum of the complex middle fibre dimensions by the actual Cartan graph length theorem. -/
theorem cartan_layer_length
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
    [Fintype J] {m : ℕ} (hb : power_bound v (g (MvPowerSeries.X none)) m)
    (hk : ∀ y, v y = 0 → (g (MvPowerSeries.X none)) ^ (m + m) * y ∈ I)
    (hf : ((Ideal.Quotient.mk I).comp g).Finite)
    {P : Type} [AddCommGroup P] [Module (MvPolynomial ι ℂ) P] [Module.Finite (MvPolynomial ι ℂ) P]
    (hrg : ∀ x : (B ⧸ I) ⊗[MvPolynomial ι ℂ] P,
      Ideal.Quotient.mk I (g (MvPowerSeries.X none)) • x = 0 → x = 0)
    (K : Ideal (B ⧸ I)) (n : ℕ) (d : ℕ → ℕ)
    (hK : let T₀ := (B ⧸ I) ⊗[MvPolynomial ι ℂ] P
      K ^ n • (⊤ : Submodule (B ⧸ I)
        (T₀ ⧸ (Ideal.Quotient.mk I (g (MvPowerSeries.X none)) •
          (⊤ : Submodule (B ⧸ I) T₀)))) = ⊥)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (e₀ : J → End ℂ (middle Q E)) (he₀ : ∀ i, IsNilpotent (e₀ i))
    (ξ : J → (leviRing s H →ₐ[ℂ] Ω))
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (hcover : ClassicalCover s)
    (χ : J → (CoverRing.ring s →ₐ[ℂ] Ω))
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
    letI : Module (MvPolynomial ι ℂ) ↥M := Module.compHom ↥M γ.toRingHom
    let c : Ω := algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
      (transverse_series α (MvPowerSeries.X none))
    let y := fun i : J ↦ regularOperator (regularPointMap (ξ i) (End ℂ (middle Q E)))
      (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] e₀ i)
    let X := fun i : J ↦ geometricConjugation s (χ i)
      (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω (y i))
    (∀ i : J, chartSeriesPoint α U b (Ω := Ω) v I hj i = X i) →
    ∀ f : P →ₗ[MvPolynomial ι ℂ] ↥M,
    IsLocalizedModule (Submonoid.powers (matrixChartPolynomial b (matrixChartEntry U none))) f →
    let q := (Ideal.Quotient.mk I).comp g
    letI := (q.comp (orbit_section α).toRingHom).toAlgebra
    let T₀ := (B ⧸ I) ⊗[MvPolynomial ι ℂ] P
    let Q₀ := T₀ ⧸ (Ideal.Quotient.mk I (g (MvPowerSeries.X none)) • (⊤ : Submodule (B ⧸ I) T₀))
    (∀ j < n, Nonempty (Basis (Fin (d j)) (MvPowerSeries α ℂ)
      (orbit_power (MvPowerSeries α ℂ) Q₀ K j ⧸
        (orbit_power (MvPowerSeries α ℂ) Q₀ K (j+1)).comap
          (orbit_power (MvPowerSeries α ℂ) Q₀ K j).subtype))) →
    ∑ j ∈ Finset.range n, d j = ∑ i : J, finrank ℂ (Fibre N (e₀ i)) := by
  dsimp only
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
  letI : Module (MvPolynomial ι ℂ) ↥M := Module.compHom ↥M γ.toRingHom
  letI tower := laurent_cartan_algebra (C := C) hE s N U b hs hU
    (laurent_cartan_parameter hE s N U b hs hU) ↥M
  intro hpt f hfLoc
  letI := hfLoc
  intro hbases
  obtain ⟨ψ, hψ, _, hsum⟩ :=
    cartan_graph_length α (A := MvPolynomial ι ℂ) (C := C)
      (N := ↥M) (P := P) (v := v) (g := g) I hg rfl hb hj hk hf ht f hrg K n d hK hbases
  exact hsum.trans
    (cartan_layer_sum (N := N) hE s α U hU b v I hj g hg hℂ ht ψ hψ
      hs hn e₀ he₀ ξ r hr hcover χ hl hc ρ hρ hgen hpt)

end BMSZ.Theory.LeviExtension.CompactBase
