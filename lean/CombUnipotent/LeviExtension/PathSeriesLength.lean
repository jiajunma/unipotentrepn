import CombUnipotent.LeviExtension.PathGraphMatrix
import CombUnipotent.LeviExtension.CartanLayerLength

/-! # Compute the completed central layer sum from the affine entries of distinct corrected formal paths -/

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
/-- Compute the completed central layer sum from the affine entries of distinct corrected formal paths. -/
theorem path_series_length
    (U : Submodule ℂ (End ℂ V)) (hU : Q.p ≤ U)
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    [IsLocalization.Away (matrixChartPolynomial b (matrixChartEntry U none)) C]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra (MvPolynomial ι ℂ) (B ⧸ I)]
    (hj : I ≤ RingHom.ker v)
    [Algebra ℂ B] (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] B)
    (hg : common_section v g.toRingHom)
    (δ : MvPolynomial ι ℂ →ₐ[ℂ] B)
    (hδ : ∀ q, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) q = Ideal.Quotient.mk I (δ q))
    (hδt : δ (matrixChartPolynomial b (matrixChartEntry U none)) = g (MvPowerSeries.X none))
    [Fintype J] {m : ℕ} (hb : power_bound v (g (MvPowerSeries.X none)) m)
    (hk : ∀ y, v y = 0 → (g (MvPowerSeries.X none)) ^ (m + m) * y ∈ I)
    (hf : ((Ideal.Quotient.mk I).comp g.toRingHom).Finite)
    {P : Type} [AddCommGroup P] [Module (MvPolynomial ι ℂ) P] [Module.Finite (MvPolynomial ι ℂ) P]
    (hrg : ∀ x : (B ⧸ I) ⊗[MvPolynomial ι ℂ] P,
      Ideal.Quotient.mk I (g (MvPowerSeries.X none)) • x = 0 → x = 0)
    (K : Ideal (B ⧸ I)) (n : ℕ) (d : ℕ → ℕ)
    (hK : let T₀ := (B ⧸ I) ⊗[MvPolynomial ι ℂ] P
      K ^ n • (⊤ : Submodule (B ⧸ I)
        (T₀ ⧸ (Ideal.Quotient.mk I (g (MvPowerSeries.X none)) •
          (⊤ : Submodule (B ⧸ I) T₀)))) = ⊥)
    {Λ : Type} [Fintype Λ] (p : Λ → B →ₐ[ℂ] MvPowerSeries Unit ℂ)
    (hI : ∀ a, I ≤ RingHom.ker (p a).toRingHom)
    (ht : ∀ a, p a (g (MvPowerSeries.X none)) = MvPowerSeries.X ())
    (hw : ∀ a (w : α), p a (g (MvPowerSeries.X (some w))) = 0)
    (hi : Function.Injective p) (hcard : Fintype.card Λ = Fintype.card J)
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
    let γ := laurentCartanAction hE s N U b hs hU
    letI : Module C ↥M := Module.compHom ↥M
      (IsLocalization.Away.lift (S := C) (g := γ.toRingHom)
        (matrixChartPolynomial b (matrixChartEntry U none))
        (laurent_cartan_parameter hE s N U b hs hU))
    letI : Module (MvPolynomial ι ℂ) ↥M := Module.compHom ↥M γ.toRingHom
    let c : Ω := algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
      (transverse_series α (MvPowerSeries.X none))
    let y := fun i : Λ ↦ regularOperator (regularPointMap (ξ i) (End ℂ (middle Q E)))
      (fun h : H ↦ (r h).conj.toLinearMap) ((1 : Ω) ⊗ₜ[ℂ] e₀ i)
    let X := fun i : Λ ↦ geometricConjugation s (χ i)
      (c • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω (y i))
    (∀ a : Λ, ∀ l : Dual ℂ (End ℂ V),
      algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
        (algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))
          (p a (δ (matrixChartPolynomial b (matrixChartEntry U (some l)))))) =
        read l (X a)) →
    ∀ f : P →ₗ[MvPolynomial ι ℂ] ↥M,
    IsLocalizedModule (Submonoid.powers (matrixChartPolynomial b (matrixChartEntry U none))) f →
    let q := (Ideal.Quotient.mk I).comp g.toRingHom
    letI := (q.comp (orbit_section α).toRingHom).toAlgebra
    let T₀ := (B ⧸ I) ⊗[MvPolynomial ι ℂ] P
    let Q₀ := T₀ ⧸ (Ideal.Quotient.mk I (g (MvPowerSeries.X none)) • (⊤ : Submodule (B ⧸ I) T₀))
    (∀ j < n, Nonempty (Basis (Fin (d j)) (MvPowerSeries α ℂ)
      (orbit_power (MvPowerSeries α ℂ) Q₀ K j ⧸
        (orbit_power (MvPowerSeries α ℂ) Q₀ K (j+1)).comap
          (orbit_power (MvPowerSeries α ℂ) Q₀ K j).subtype))) →
    ∑ j ∈ Finset.range n, d j = ∑ i : Λ, finrank ℂ (Fibre N (e₀ i)) := by
  dsimp only
  intro hY f hfLoc hbases
  have hℂ : ∀ c : ℂ, algebraMap (MvPolynomial ι ℂ) (B ⧸ I) (MvPolynomial.C c) =
      Ideal.Quotient.mk I
        (g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) c)) := by
    intro c
    rw [hδ]
    refine congrArg (fun z : B ↦ Ideal.Quotient.mk I z) ?_
    calc
      δ (MvPolynomial.C c) =
          δ (algebraMap ℂ (MvPolynomial ι ℂ) c) := by
        rw [MvPolynomial.algebraMap_eq]
      _ = algebraMap ℂ B c := δ.commutes c
      _ = g (algebraMap ℂ (MvPowerSeries (Option α) ℂ) c) :=
        (g.commutes c).symm
  have ht' : algebraMap (MvPolynomial ι ℂ) (B ⧸ I)
        (matrixChartPolynomial b (matrixChartEntry U none)) =
      Ideal.Quotient.mk I (g (MvPowerSeries.X none)) := by
    rw [hδ, hδt]
  obtain ⟨e, he⟩ :=
    path_graph_matrix α U b (Ω := Ω) v I hj g δ.toRingHom p hb hk hg
      hI ht hw hi hcard hℂ hδ _ hY
  have hlen :=
    cartan_layer_length (N := N) (C := C) (P := P) hE s α U hU b v I hj
      g.toRingHom hg hℂ ht' hb hk hf hrg K n d hK hs hn
      (fun i ↦ e₀ (e.symm i)) (fun i ↦ he₀ (e.symm i))
      (fun i ↦ ξ (e.symm i)) r hr hcover (fun i ↦ χ (e.symm i))
      hl hc ρ hρ hgen
  dsimp only at hlen
  have hsum := hlen (fun i ↦ by
      simpa only [e.apply_symm_apply] using he (e.symm i)) f hfLoc hbases
  refine hsum.trans ?_
  exact Equiv.sum_comp e.symm (fun i : Λ ↦ finrank ℂ (Fibre N (e₀ i)))

end BMSZ.Theory.LeviExtension.CompactBase
