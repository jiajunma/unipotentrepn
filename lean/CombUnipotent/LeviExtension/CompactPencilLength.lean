import CombUnipotent.LeviExtension.CompactPencilFamily
import CombUnipotent.LeviExtension.LeviMiddleEquiv
import CombUnipotent.LeviExtension.CorrectedPathLength
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Compute the full transverse length from realized signed pencils separated modulo commutators -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct Pointwise

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC BMSZ.Orbit.Eigenflag
open BMSZ Levi
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial

variable (α : Type) [Finite α] {J : Type}
variable {ι C : Type} [Fintype ι] [DecidableEq ι] [CommRing C] [Algebra (MvPolynomial ι ℂ) C]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Compute the full transverse length from realized signed pencils separated modulo commutators. -/
theorem compact_pencil_length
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
    (w : ↥(orbit_directions Q T ⊓ Q.p) ≃ₗ[ℂ] (α → ℂ))
    (e : (↥(orbit_directions Q T ⊓ Q.p) × ℂ) ≃ₗ[ℂ] (Option α → ℂ))
    (p : Q.g × ℂ →ₗ[ℂ] ↥(orbit_directions Q T ⊓ Q.p))
    (hW : linear_model b w p W) (hp : p (0, 1) = 0)
    (he : ∀ y : ↥(orbit_directions Q T ⊓ Q.p) × ℂ, ∀ i : Option α, e y i = i.elim y.2 (w y.1))
    (hp₀ : ∀ x : ↥(orbit_directions Q T ⊓ Q.p), p (⟨x.val,x.prop.2.1⟩,0) = x)
    {P : Type} [AddCommGroup P] [Module (MvPolynomial ι ℂ) P] [Module.Finite (MvPolynomial ι ℂ) P]
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (e₀ : Λ → End ℂ (middle Q E)) (hmid : ∀ i, e₀ i ∈ hE.adapted.space.p)
    (hcols : ∀ i, HasColumns (e₀ i) xs)
    (A : Λ → End ℂ V) (hA : ∀ i, A i ∈ Q.p)
    (R : Λ → ↥(orbit_directions Q T ⊓ Q.p) × ℂ → End ℂ V)
    (hR : ∀ i, regular_vector e (R i)) (hRmem : ∀ i, near_zero e (fun y ↦ R i y ∈ Q.p))
    (hloc : ∀ i, near_zero e (fun y ↦ e y none ≠ 0 →
      ∃ (g : G) (h : H), T + (e y none) • A i + (e y none)^2 • R i y =
        (s.rep g).conj (e y none • grading hE + (s.rep h.val).conj (middleLift hE (e₀ i)))))
    (hne : ∀ i j, i ≠ j → ∀ Z : End ℂ V, A i - A j ≠ ⁅Z,T⁆)
    (hcover : ClassicalCover s)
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
  classical
  obtain ⟨r, hr⟩ := levi_middle_equiv (s := s) hl
  let Ω := AlgebraicClosure (FractionRing (MvPowerSeries Unit ℂ))
  obtain ⟨D, χ, ξ, hi, hz, ho, hx⟩ :=
    compact_pencil_family (Ω := Ω) hE hl r hr e₀ (grading hE) T hT w e p he hp₀ A hA R
      hR hRmem hloc hne
  exact corrected_path_length (Ω := Ω) (C := C) (N := N) (P := P) hE s α T hT xs b v hj g hg
    hb hk hf hcard W ht hw p w hW hp D hi hz ho hs hn e₀ hmid hcols ξ r hr hcover χ hl hc ρ hρ
    hgen hx

end BMSZ.Theory.LeviExtension.CompactBase
