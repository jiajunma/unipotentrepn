import CombUnipotent.LeviExtension.CovariantLatticeFormula
import CombUnipotent.LeviExtension.CovariantLatticeRegular
import CombUnipotent.LeviExtension.LatticeOrbitExtend
import CombUnipotent.LeviExtension.LatticeOrbitUnit
import CombUnipotent.LeviExtension.LatticeOrbitMul
import CombUnipotent.LeviExtension.LatticeOrbitFinite
import CombUnipotent.LeviExtension.LatticeTranslateTransfer

/-! # A single stable and regular lattice on the full compact cover -/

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

/-- A single stable and regular lattice on the full compact cover -/
theorem lattice_orbit_regular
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
      (∀ g : G, ∀ x ∈ P,
        covariantTranslate hE hcover hl
          (fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (Dρ h)) g x ∈ P) ∧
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
  obtain ⟨P, hfin, hloc, hreg⟩ :=
    covariant_lattice_formula (N := N) hE s b hb hs hn hcover hl hc ρ hgen
  let D := fun h : H ↦ laurentDegreeAction (Poly (middle Q E)) N (Dρ h)
  obtain ⟨L, hPL, hLfin, hLloc, hLstable⟩ :=
    lattice_orbit_extend M hm γ
      (D := covariantTranslate hE hcover hl D)
      (by intro g x k; rfl)
      (fun g ↦ lattice_translate_transfer hE s N b hs g)
      (lattice_orbit_finite hE s hcover hl D)
      (lattice_orbit_unit hE s hcover hl D)
      (lattice_orbit_mul hE s hcover hl D)
      (matrixChartPolynomial b (matrixChartEntry Q.g none))
      P hfin hloc
  refine ⟨L, hLfin, hLloc, ?_, ?_⟩
  · exact hLstable
  · intro T ht
    exact covariant_lattice_regular (M := ↥M) (xs := xs) (T := T)
      hE s N b hs L (by intro f x; rfl) ht hb

end BMSZ.Theory.LeviExtension.CompactBase
