import CombUnipotent.LeviExtension.CartanPathLift
import CombUnipotent.LeviExtension.PathSeriesLength
import CombUnipotent.Orbit.Eigenflag.AffineLayerBasis

/-! # Compute the central layer sum in the actual incidence completion using the translated polynomial chart and the geometric corrected paths -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct Pointwise

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC BMSZ.Orbit.Eigenflag
open BMSZ Levi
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

variable (α : Type) [Finite α] {J : Type}
    [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
variable {ι C : Type} [Fintype ι] [DecidableEq ι] [CommRing C] [Algebra (MvPolynomial ι ℂ) C]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Compute the central layer sum in the actual incidence completion using the translated polynomial chart and the geometric corrected paths. -/
theorem cartan_path_length
    (T : End ℂ V) (hT : T ∈ Q.p) (xs : DualPart)
    (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    [IsLocalization.Away (matrixChartPolynomial b (matrixChartEntry Q.g none)) C]
    (v : image_completion T xs (finrank ℂ E) b →+* (J → MvPowerSeries (Option α) ℂ))
    (hj : cartan_equations T xs (finrank ℂ E) b ≤ RingHom.ker v)
    (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] image_completion T xs (finrank ℂ E) b)
    (hg : common_section v g.toRingHom)
    [Fintype J] {m : ℕ} (hb : power_bound v (g (MvPowerSeries.X none)) m)
    (hk : ∀ y, v y = 0 → (g (MvPowerSeries.X none)) ^ (m + m) * y ∈
      cartan_equations T xs (finrank ℂ E) b)
    (hf : ((Ideal.Quotient.mk (cartan_equations T xs (finrank ℂ E) b)).comp g.toRingHom).Finite)
    {Λ : Type} [Fintype Λ] (hcard : Fintype.card Λ = Fintype.card J)
    (W : α → MvPolynomial ι ℂ)
    (ht : g (MvPowerSeries.X none) =
      image_class T xs (finrank ℂ E) b (matrixChartPolynomial b (matrixChartEntry Q.g none)))
    (hw : ∀ w, g (MvPowerSeries.X (some w)) = image_class T xs (finrank ℂ E) b (W w))
    (q : Λ → MvPolynomial ι ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)
    (hO : ∀ d i, origin Unit ℂ (q d (MvPolynomial.X i)) = 0)
    (hL : ∀ d, image_equations T xs (finrank ℂ E) b ≤ RingHom.ker (q d).toRingHom)
    (hJ : ∀ d i, q d (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) = 0)
    (hqt : ∀ d, q d (matrixChartPolynomial b (matrixChartEntry Q.g none)) = MvPowerSeries.X ())
    (hqw : ∀ d w, q d (W w) = 0)
    {P : Type} [AddCommGroup P] [Module (MvPolynomial ι ℂ) P] [Module.Finite (MvPolynomial ι ℂ) P]
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (e₀ : Λ → End ℂ (middle Q E)) (he₀ : ∀ i, IsNilpotent (e₀ i))
    (ξ : Λ → (leviRing s H →ₐ[ℂ] Ω))
    (r : H → (middle Q E ≃ₗ[ℂ] middle Q E))
    (hr : ∀ h : H, ∀ x : middle Q E, ((r h) x : V) = s.rep h.val x)
    (hcover : ClassicalCover s)
    (χ : Λ → (CoverRing.ring s →ₐ[ℂ] Ω))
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
    let γ := laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)
    letI : Module C ↥M := Module.compHom ↥M
      (IsLocalization.Away.lift (S := C) (g := γ.toRingHom)
        (matrixChartPolynomial b (matrixChartEntry Q.g none))
        (laurent_cartan_parameter hE s N Q.g b hs (fun _ h ↦ h.1)))
    letI : Module (MvPolynomial ι ℂ) ↥M := Module.compHom ↥M γ.toRingHom
    let c : Ω := algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
      (transverse_series α (MvPowerSeries.X none))
    let y := fun i : Λ ↦ regularOperator (regularPointMap (ξ i) (End ℂ (middle Q E)))
      (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] e₀ i)
    let X := fun i : Λ ↦ geometricConjugation s (χ i)
      (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω (y i))
    Function.Injective X →
    ( ∀ d, ∀ l : Dual ℂ (Module.End ℂ V),
      algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
        (algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))
          (q d (matrixChartPolynomial b (matrixChartEntry Q.g (some l))))) =
        read l (X d - ((1 : Ω) ⊗ₜ[ℂ] T))) →
    ∀ f : P →ₗ[MvPolynomial ι ℂ] ↥M,
    IsLocalizedModule (Submonoid.powers (matrixChartPolynomial b (matrixChartEntry Q.g none))) f →
    let B := image_completion T xs (finrank ℂ E) b
    let I : Ideal B := cartan_equations T xs (finrank ℂ E) b
    let δ := (image_class T xs (finrank ℂ E) b).comp (centeredChartShift b (⟨T,hT.1⟩,0))
    letI : Algebra (MvPolynomial ι ℂ) (B ⧸ I) := ((Ideal.Quotient.mk I).comp δ.toRingHom).toAlgebra
    letI : Module (MvPolynomial ι ℂ) (B ⧸ I) := Algebra.toModule
    ∀ (K : Ideal (B ⧸ I)) (n : ℕ) (d : ℕ → ℕ),
    (∀ x : (B ⧸ I) ⊗[MvPolynomial ι ℂ] P,
      Ideal.Quotient.mk I (g (MvPowerSeries.X none)) • x = 0 → x = 0) →
    (let T₀ := (B ⧸ I) ⊗[MvPolynomial ι ℂ] P
     K ^ n • (⊤ : Submodule (B ⧸ I)
        (T₀ ⧸ (Ideal.Quotient.mk I (g (MvPowerSeries.X none)) •
          (⊤ : Submodule (B ⧸ I) T₀)))) = ⊥) →
    let q := (Ideal.Quotient.mk I).comp g.toRingHom
    (∀ j < n, Nonempty (affine_layer_basis P
      ((Ideal.Quotient.mk I).comp δ.toRingHom) (q.comp (orbit_section α).toRingHom)
      (Ideal.Quotient.mk I (g (MvPowerSeries.X none))) K j (d j))) →
    ∑ j ∈ Finset.range n, d j = ∑ i : Λ, finrank ℂ (Fibre N (e₀ i)) := by
  intro D M hm γ c y X hsep hcoord f hloc
  obtain ⟨hδt, p, hp, hI, htime, horbit, hi, hY⟩ :=
    cartan_path_lift T xs (finrank ℂ E) b hT g W ht hw q hO hL hJ hqt hqw _ hsep hcoord
  intro B I δ
  letI : Algebra (MvPolynomial ι ℂ) (image_completion T xs (finrank ℂ E) b ⧸ I) :=
    ((Ideal.Quotient.mk I).comp δ.toRingHom).toAlgebra
  intro K n d hrg hK q₀ hbases
  exact path_series_length (N := N) (C := C) (P := P) hE s α Q.g (fun _ h ↦ h.1) b v I hj g hg δ
    (fun _ => rfl) hδt hb hk hf hrg K n d hK p hI htime horbit hi hcard hs hn e₀ he₀ ξ r hr
    hcover χ hl hc ρ hρ hgen hY f hloc hbases

end BMSZ.Theory.LeviExtension.CompactBase
