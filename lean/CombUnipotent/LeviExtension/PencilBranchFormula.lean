import CombUnipotent.LeviExtension.PencilLimitLift
import CombUnipotent.LeviExtension.PencilBranchTest
import CombUnipotent.LeviExtension.PencilBranchDimension
import CombUnipotent.LeviExtension.PencilLimitMatrix
import CombUnipotent.LeviExtension.CartanPositiveLength
import CombUnipotent.LeviExtension.CartanTermShape

/-! # Transverse length over a permitted term in the good doubling -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct Pointwise

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC BMSZ.Orbit.Eigenflag
open BMSZ Levi SYD BMSZ.Analysis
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
open DualPart (momentDescent)

variable {ι C : Type} [Fintype ι] [DecidableEq ι] [CommRing C] [Algebra (MvPolynomial ι ℂ) C]
    {ξ : Kind} {xs : DualPart} {j : ℕ} {Y : SYD} {D : ILS} {c : Signs} {T : End ℂ V}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Transverse length over a permitted term in the good doubling -/
theorem pencil_branch_formula
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hsize : 2 ≤ xs.sum)
    (hy : Permitted ξ.dual (kappa ξ xs.sum j) Y) (hu : first (cols Y) = first (momentDescent xs j))
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0) (ht : T ∈ Q.p)
    (hcol : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D)
    (ha : c ∈ choices ξ.dual (kappa ξ xs.sum j) Y)
    (he : point D.unmark = point (term ξ.dual (kappa ξ xs.sum j) Y c))
    {x : End ℂ (middle Q E)} (hx : x ∈ hE.adapted.space.p) (hnx : IsNilpotent x) (hfx : Fits hE.adapted.space x (MYD.positive Y))
    (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    [IsLocalization.Away (matrixChartPolynomial b (matrixChartEntry Q.g none)) C]
    {P : Type} [AddCommGroup P] [Module (MvPolynomial ι ℂ) P] [Module.Finite (MvPolynomial ι ℂ) P]
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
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
    let B := image_completion T (cols Y) (finrank ℂ E) b
    let I := cartan_equations T (cols Y) (finrank ℂ E) b
    let a := image_class T (cols Y) (finrank ℂ E) b
    ∃ (r : ℕ) (g : MvPowerSeries (Option (Fin r)) ℂ →ₐ[ℂ] B)
      (w : ↥(orbit_directions Q T ⊓ Q.p) ≃ₗ[ℂ] (Fin r → ℂ))
      (p : Q.g × ℂ →ₗ[ℂ] ↥(orbit_directions Q T ⊓ Q.p))
      (W : Fin r → MvPolynomial ι ℂ),
      (∀ x : ↥(orbit_directions Q T ⊓ Q.p), p (⟨x.val,x.prop.2.1⟩,0) = x) ∧
      (∀ z : ℂ, p (0,z) = 0) ∧ linear_model b w p W ∧
      ((Ideal.Quotient.mk I).comp g.toRingHom).Finite ∧
      g (MvPowerSeries.X none) = a (matrixChartPolynomial b (matrixChartEntry Q.g none)) ∧
      (∀ i, g (MvPowerSeries.X (some i)) = a (W i)) ∧
      ∀ f : P →ₗ[MvPolynomial ι ℂ] ↥M,
      IsLocalizedModule (Submonoid.powers (matrixChartPolynomial b (matrixChartEntry Q.g none))) f →
      let δ := (image_class T (cols Y) (finrank ℂ E) b).comp (centeredChartShift b (⟨T,ht.1⟩,0))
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
        ((Ideal.Quotient.mk I).comp δ.toRingHom) (q.comp (orbit_section (Fin r)).toRingHom)
        (Ideal.Quotient.mk I (g (MvPowerSeries.X none))) K j (d j))) →
      ∑ j ∈ Finset.range n, d j = SYD.multiplicity ξ.dual (kappa ξ xs.sum j) (rows Y) * finrank ℂ (Fibre N x) := by
  obtain ⟨Λ, inst, A, R, hcount, hA, hR, hRmem, hloc, hne⟩ :=
    pencil_limit_lift hE s H h hp hsize hy hu hk hr ht hcol hf ha he hx hnx hfx
  letI : Fintype Λ := inst
  have hperm : Permitted ξ.dual (finrank ℂ ↥E) Y := by
    rw [hk]
    exact hy
  have hcols : HasColumns T (induceComplex ξ.dual (finrank ℂ ↥E) (cols Y)) := by
    rw [hk]
    exact cartan_term_shape hy ha ht hcol.nilpotent hf he
  have hcard : Fintype.card Λ = (if exceptional (orthogonal ξ.dual) (finrank ℂ ↥E) (cols Y) then (if value D.unmark (position (cols Y) (finrank ℂ ↥E)) = eqPair 1 then 2 else 0) else 1) := by
    rw [hk]
    exact pencil_branch_test hy he hcount
  have eq : (∑ _i : Λ, finrank ℂ (Fibre N x)) = SYD.multiplicity ξ.dual (kappa ξ xs.sum j) (rows Y) * finrank ℂ (Fibre N x) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, pencil_branch_dimension hr hy ha ht hcol.nilpotent hf he hcount]
  rw [← eq]
  exact cartan_positive_length (C := C) (P := P) (N := N) hE s T ht hr hperm hcols hf b hcard hs hn (fun _ : Λ => x) (fun _ => hx) (fun _ => pencil_limit_matrix hx hnx hfx) A hA R hR hRmem hloc hne hcover hl hc ρ hρ hgen

end BMSZ.Theory.LeviExtension.CompactBase
