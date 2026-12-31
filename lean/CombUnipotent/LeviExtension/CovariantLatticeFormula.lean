import CombUnipotent.LeviExtension.CovariantLatticeModule
import CombUnipotent.LeviExtension.CovariantLatticeFinite
import CombUnipotent.LeviExtension.CovariantLatticeRegular

/-! # A finite regular lattice for the Laurent covariants -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct Pointwise

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC BMSZ.Orbit.Eigenflag
open BMSZ Levi SYD BMSZ.Analysis
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule
open LaurentPolynomial
open DualPart (momentDescent)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {xs : DualPart}
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- A finite regular lattice for the Laurent covariants -/
theorem covariant_lattice_formula
    [Module.Finite (Poly (middle Q E)) N]
    (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hb : output hE.adapted.space xs ≤ Module.annihilator (Poly (middle Q E)) N)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (hcover : ClassicalCover s)
    (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ N)
    (hgen : ∀ h : H, ∀ (r : middle Q E ≃ₗ[ℂ] middle Q E),
      (∀ x : middle Q E, (r x : V) = (s.rep h.val) x) →
      ∀ (b : Coordinate (middle Q E)) (n : N),
        ρ h⁻¹ ((MvPolynomial.X b : Poly (middle Q E)) • n) =
          (MvPolynomial.X (b.comp r.conj.toLinearMap) : Poly (middle Q E)) • ρ h⁻¹ n) :
    letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N := (Module.isTorsionBySet_annihilator _ _).isScalarTower
    let Dρ : H → End ℂ N := fun h ↦ ρ h⁻¹
    let M := covariantModule hE hl
      (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (Dρ h))
    let hm : ∀ a : laurentRing hE s N, ∀ x ∈ M, a.val • x ∈ M :=
      ambient_laurent_action hE s hs hcover hl Dρ hgen
    letI : Module (laurentRing hE s N) ↥M := stableFunctionModule _ M hm
    let γ := laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)
    letI : Module (MvPolynomial ι ℂ) ↥M := Module.compHom ↥M γ.toRingHom
    ∃ P : Submodule (MvPolynomial ι ℂ) ↥M,
      Module.Finite (MvPolynomial ι ℂ) ↥P ∧
      IsLocalizedModule (Submonoid.powers (matrixChartPolynomial b (matrixChartEntry Q.g none))) P.subtype ∧
      ∀ (T : End ℂ V) (ht : T ∈ Q.p),
        let B := image_completion T xs (finrank ℂ E) b
        let I := cartan_equations T xs (finrank ℂ E) b
        let δ := (image_class T xs (finrank ℂ E) b).comp (centeredChartShift b (⟨T, ht.1⟩, 0))
        letI : Algebra (MvPolynomial ι ℂ) (B ⧸ I) := ((Ideal.Quotient.mk I).comp δ.toRingHom).toAlgebra
        letI : Module (MvPolynomial ι ℂ) (B ⧸ I) := Algebra.toModule
        ∀ x : (B ⧸ I) ⊗[MvPolynomial ι ℂ] ↥P, (Ideal.Quotient.mk I (image_class T xs (finrank ℂ E) b (matrixChartPolynomial b (matrixChartEntry Q.g none)))) • x = 0 → x = 0 := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  let Dρ : H → End ℂ N := fun h ↦ ρ h⁻¹
  let M := covariantModule hE hl
    (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (Dρ h))
  let hm : ∀ a : laurentRing hE s N, ∀ x ∈ M, a.val • x ∈ M :=
    ambient_laurent_action hE s hs hcover hl Dρ hgen
  letI : Module (laurentRing hE s N) ↥M := stableFunctionModule _ M hm
  let γ := laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)
  letI : Module (MvPolynomial ι ℂ) ↥M := Module.compHom ↥M γ.toRingHom
  letI : Module.Finite (laurentRing hE s N) ↥M :=
    covariant_lattice_finite (N := N) hE s hcover hl hc hn ρ hs hm
  obtain ⟨P, hPfin, hPloc⟩ := covariant_lattice_module hE s N b hs ↥M
  refine ⟨P, hPfin, hPloc, ?_⟩
  intro T ht
  exact covariant_lattice_regular (M := ↥M) (xs := xs) (T := T) hE s N b hs P
    (by intro f x; rfl) ht hb

end BMSZ.Theory.LeviExtension.CompactBase
