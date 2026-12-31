import CombUnipotent.LeviExtension.UniformCompleted
import CombUnipotent.LeviExtension.LatticeOrbitCoefficient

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
set_option maxHeartbeats 2200000

set_option synthInstance.maxHeartbeats 300000 in
/-- The signed coefficient comparison on a single stable lattice with the canonical reduced support filtration. -/
theorem lattice_signed_coefficient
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
      ∀ (T : End ℂ V) (D : ILS) (ht : T ∈ Q.p)
        (hcol : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits Q T D),
        let B := image_completion T (momentDescent xs j) (finrank ℂ E) b
        let I := cartan_equations T (momentDescent xs j) (finrank ℂ E) b
        let a := image_class T (momentDescent xs j) (finrank ℂ E) b
        ∃ (r : ℕ) (g : MvPowerSeries (Option (Fin r)) ℂ →ₐ[ℂ] B)
          (w : ↥(orbit_directions Q T ⊓ Q.p) ≃ₗ[ℂ] (Fin r → ℂ))
          (p : Q.g × ℂ →ₗ[ℂ] ↥(orbit_directions Q T ⊓ Q.p))
          (W : Fin r → MvPolynomial ι ℂ),
          (∀ x : ↥(orbit_directions Q T ⊓ Q.p), p (⟨x.val,x.prop.2.1⟩,0) = x) ∧
          (∀ z : ℂ, p (0,z) = 0) ∧ linear_model b w p W ∧
          ((Ideal.Quotient.mk I).comp g.toRingHom).Finite ∧
          g (MvPowerSeries.X none) = a (matrixChartPolynomial b (matrixChartEntry Q.g none)) ∧
          (∀ i, g (MvPowerSeries.X (some i)) = a (W i)) ∧
          let δ := (image_class T (momentDescent xs j) (finrank ℂ E) b).comp (centeredChartShift b (⟨T,ht.1⟩,0))
          letI : Algebra (MvPolynomial ι ℂ) (B ⧸ I) := ((Ideal.Quotient.mk I).comp δ.toRingHom).toAlgebra
          letI : Module (MvPolynomial ι ℂ) (B ⧸ I) := Algebra.toModule
          (∀ x : (B ⧸ I) ⊗[MvPolynomial ι ℂ] ↥P,
            Ideal.Quotient.mk I (g (MvPowerSeries.X none)) • x = 0 → x = 0) ∧
          let K := Ideal.map (algebraMap (MvPolynomial ι ℂ) (B ⧸ I))
            (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ E]))
          ∃ n : ℕ, 0 < n ∧
          (let T₀ := (B ⧸ I) ⊗[MvPolynomial ι ℂ] ↥P
           K ^ n • (⊤ : Submodule (B ⧸ I)
              (T₀ ⧸ (Ideal.Quotient.mk I (g (MvPowerSeries.X none)) •
                (⊤ : Submodule (B ⧸ I) T₀)))) = ⊥) ∧
          ∀ d : ℕ → ℕ,
          let q := (Ideal.Quotient.mk I).comp g.toRingHom
          (∀ j < n, Nonempty (affine_layer_basis ↥P
            ((Ideal.Quotient.mk I).comp δ.toRingHom) (q.comp (orbit_section (Fin r)).toRingHom)
            (Ideal.Quotient.mk I (g (MvPowerSeries.X none))) K j (d j))) →
          ((∑ i ∈ Finset.range n, d i : ℕ) : ℤ) = inductionMap ξ.dual (kappa ξ xs.sum j)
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
  dsimp only
  obtain ⟨P, hPfin, hPloc, hPstab, hPchart⟩ :=
    lattice_orbit_coefficient (N := N) hE s h hp hsize hq hk hr b hb hs hn hcover hl hc ρ hρ hgen
  refine ⟨P, hPfin, hPloc, hPstab, ?_⟩
  intro T D ht hcol hf
  obtain ⟨r, g, w, p, W, hp1, hp2, hlin, hfin, hg, hW, hrest⟩ :=
    hPchart T D ht hcol hf
  obtain ⟨htime, hu⟩ := hrest
  refine ⟨r, g, w, p, W, hp1, hp2, hlin, hfin, hg, hW, htime, ?_⟩
  obtain ⟨n, hnpos, hK⟩ :=
    _root_.BMSZ.Theory.LeviExtension.Effective.uniform_completed
      (M := ↥M) (s := s) (b := b) (N := N) (hE := hE)
      h hp hsize hk hr hcol ht hs hb (fun _ _ => rfl) P g hg
  refine ⟨n, hnpos, hK, ?_⟩
  intro d
  exact hu _ n d hK

end BMSZ.Theory.LeviExtension.CompactBase
