import CombUnipotent.LeviExtension.SliceComponentSum
import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.ChartLayerSigned
import CombUnipotent.LeviExtension.UniformExponent
import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.SliceFamilyRead
import CombUnipotent.LeviExtension.SliceReadChart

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
variable {ξ : Kind} {j : ℕ}
-- Keep the expected type from expanding the fraction-field rank through its tensor products.
attribute [local irreducible] componentRank

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 550000

/-- The signed induction coefficient is the eventual sum of generic ranks of the actual lattice layers. -/
theorem lattice_signed_rank
    [Module.Finite (Poly (middle Q E)) N]
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hsize : 2 ≤ xs.sum)
    (hq : quaternionic ξ → xs.sum % 2 = 0 ∧ j % 2 = 0)
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0)
    (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hb : output hE.adapted.space (momentDescent xs j) ≤ Module.annihilator (Poly (middle Q E)) N)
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
      letI : AddCommGroup ↥P := @Submodule.addCommGroup (MvPolynomial ι ℂ) ↥M _ _ _ P
      letI : Module (MvPolynomial ι ℂ) ↥P := @Submodule.module (MvPolynomial ι ℂ) ↥M _ _ _ P
      ∀ (D : ILS)
        (J : Ideal (MvPolynomial ι ℂ)) [J.IsPrime]
        (z : MvPolynomial ι ℂ),
      J = principalEquations (signedValue (ys := (doubledOrbit ξ xs j)) (D := D) b) z →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀,
      ((∑ i ∈ Finset.range n, componentRank (MvPolynomial ι ℂ ⧸ J) ↥P (matrixChartPolynomial b (matrixChartEntry Q.g none)) (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E])) i : ℕ) : ℤ) = inductionMap ξ.dual (kappa ξ xs.sum j)
            (pencilRankCycle (orbitRanks hE.adapted.space (momentDescent xs j)) N) (point D.unmark) := by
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
  refine Exists.imp ?_ (lattice_orbit_coefficient (N := N) hE s h hp hsize hq hk hr b hb hs hn hcover hl hc ρ hρ hgen)
  intro P hpkg
  letI : AddCommGroup ↥P := @Submodule.addCommGroup (MvPolynomial ι ℂ) ↥M _ _ _ P
  letI : Module (MvPolynomial ι ℂ) ↥P := @Submodule.module (MvPolynomial ι ℂ) ↥M _ _ _ P
  letI : Module.Finite (MvPolynomial ι ℂ) ↥P := hpkg.1
  refine ⟨hpkg.1, hpkg.2.1, hpkg.2.2.1, ?_⟩
  exact slice_component_sum (M := ↥M) (b := b) (hE := hE) (N := N) (s := s) (ξ := ξ) (xs := xs) (j := j) h hp hsize hk hr hs hb (fun _ _ ↦ rfl) P
    (fun D ↦ inductionMap ξ.dual (kappa ξ xs.sum j) (pencilRankCycle (orbitRanks hE.adapted.space (momentDescent xs j)) N) (point D.unmark)) hpkg.2.2.2

end BMSZ.Theory.LeviExtension.CompactBase
