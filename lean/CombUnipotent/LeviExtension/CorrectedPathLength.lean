import CombUnipotent.LeviExtension.PencilPathLength
import CombUnipotent.LeviExtension.FormalPointConditions
import CombUnipotent.LeviExtension.CorrectedPathFamily

/-! # Evaluate the transverse central length directly on distinct corrected matrix displacements -/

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
/-- Evaluate the transverse central length directly on distinct corrected matrix displacements. -/
theorem corrected_path_length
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
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (p : Q.g × ℂ →ₗ[ℂ] Y) (w : Y ≃ₗ[ℂ] (α → ℂ))
    (hW : linear_model b w p W) (hp : p (0, 1) = 0)
    (A : Λ → MvPowerSeries Unit ℂ ⊗[ℂ] ↥Q.g) (hA : Function.Injective A)
    (hzero : ∀ i, (origin Unit ℂ).toLinearMap.rTensor ↥Q.g (A i) = 0)
    (horbit : ∀ i j, read ((LinearMap.proj j).comp w.toLinearMap)
      ((p.comp (LinearMap.inl ℂ ↥Q.g ℂ)).lTensor (MvPowerSeries Unit ℂ) (A i)) = 0)
    {P : Type} [AddCommGroup P] [Module (MvPolynomial ι ℂ) P] [Module.Finite (MvPolynomial ι ℂ) P]
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (e₀ : Λ → End ℂ (middle Q E)) (hmid : ∀ i, e₀ i ∈ hE.adapted.space.p)
    (hcols : ∀ i, HasColumns (e₀ i) xs)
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
    let u := (IsScalarTower.toAlgHom ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω).comp
      (IsScalarTower.toAlgHom ℂ (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ)))
    (∀ i, u.toLinearMap.rTensor (End ℂ V)
      (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) (A i)) + (1 : Ω) ⊗ₜ[ℂ] T = X i) →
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
  intro D M hm γ c y X u hX
  let S := MvPowerSeries Unit ℂ
  have hu : Function.Injective u :=
    (algebraMap (FractionRing S) Ω).injective.comp
      (IsFractionRing.injective S (FractionRing S))
  have hXinj : Function.Injective X :=
    corrected_path_family (u := u) (U := Q.g) (d := A) (Z := X) (x := T) hu hX hA
  choose q hO hqt hqw hread using fun i =>
    formal_point_conditions Q.g b p w W hW hp (origin Unit ℂ) u (A i)
      (MvPowerSeries.X ()) (hzero i) (by
        change MvPowerSeries.constantCoeff _ = _
        simp) (horbit i)
  refine pencil_path_length (N := N) (C := C) (P := P) hE s α T hT xs b v hj g hg hb hk hf hcard W ht hw q hO hqt hqw hs hn e₀ hmid hcols ξ r hr hcover χ hl hc ρ hρ hgen hXinj ?_
  intro d l
  change u (q d (matrixChartPolynomial b (matrixChartEntry Q.g (some l)))) = _
  have hsub : u.toLinearMap.rTensor (End ℂ V)
      (Q.g.subtype.lTensor (MvPowerSeries Unit ℂ) (A d)) =
      X d - ((1 : Ω) ⊗ₜ[ℂ] T) := (eq_sub_iff_add_eq).mpr (hX d)
  rw [hread d l, hsub]

end BMSZ.Theory.LeviExtension.CompactBase
