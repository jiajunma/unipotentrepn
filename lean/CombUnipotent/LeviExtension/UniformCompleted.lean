import CombUnipotent.LeviExtension.UniformPower
import CombUnipotent.LeviExtension.CenteredChartSectionTime
import CombUnipotent.LeviExtension.LatticeOrbitCoefficient

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
open scoped Pointwise
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} {hE : Isotropic Q E} {s : Cover G Q}
    {N : Type} [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι] {b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {T : End ℂ V} {xs : DualPart} {ξ : Kind} {j : ℕ} {o : Bool}

set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- The chart parameter defines the same nilpotent special fibre in centred coordinates. -/
theorem uniform_completed
    (h : Good ξ xs j)
    (hp : Partition (orthogonal ξ) xs)
    (hn : 2 ≤ xs.sum)
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType Q ξ.dual 0)
    (hc : HasColumns T (doubledOrbit ξ xs j))
    (ht : T ∈ Q.p)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hb : output hE.adapted.space (momentDescent xs j) ≤ Module.annihilator (Poly (middle Q E)) N)
    {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℂ) M] [Module (laurentRing hE s N) M]
      (ha : ∀ a : MvPolynomial ι ℂ, ∀ x : M, a • x =
        (laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)).toRingHom a • x)
      (P : Submodule (MvPolynomial ι ℂ) M)
    {r : ℕ}
    (g : MvPowerSeries (Option (Fin r)) ℂ →ₐ[ℂ]
      image_completion T (momentDescent xs j) (finrank ℂ E) b)
    (hg : g (MvPowerSeries.X none) =
      image_class T (momentDescent xs j) (finrank ℂ E) b (matrixChartPolynomial b (matrixChartEntry Q.g none))) :
    let B := image_completion T (momentDescent xs j) (finrank ℂ E) b
    let I := cartan_equations T (momentDescent xs j) (finrank ℂ E) b
    let a := image_class T (momentDescent xs j) (finrank ℂ E) b
    let δ := a.comp (centeredChartShift b (⟨T, ht.1⟩, 0))
    letI : Algebra (MvPolynomial ι ℂ) (B ⧸ I) := ((Ideal.Quotient.mk I).comp δ.toRingHom).toAlgebra
    letI : Module (MvPolynomial ι ℂ) (B ⧸ I) := Algebra.toModule
    ∃ n : ℕ, 0 < n ∧
      (Ideal.map (algebraMap (MvPolynomial ι ℂ) (B ⧸ I))
        (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ E]))) ^ n •
        (⊤ : Submodule (B ⧸ I) (((B ⧸ I) ⊗[MvPolynomial ι ℂ] ↥P) ⧸
          (Ideal.Quotient.mk I (g (MvPowerSeries.X none)) • (⊤ : Submodule (B ⧸ I) ((B ⧸ I) ⊗[MvPolynomial ι ℂ] ↥P))))) = ⊥ := by
  intro B I a δ
  letI : Algebra (MvPolynomial ι ℂ) (B ⧸ I) := ((Ideal.Quotient.mk I).comp δ.toRingHom).toAlgebra
  letI : Module (MvPolynomial ι ℂ) (B ⧸ I) := Algebra.toModule
  obtain ⟨n, hn_pos, hpow⟩ :=
    uniform_layer_power (hE := hE) (s := s) (b := b) h hp hn hk hr hc ht hs hb
  have hscalar :
      Ideal.Quotient.mk I (g (MvPowerSeries.X none)) =
        algebraMap (MvPolynomial ι ℂ) (B ⧸ I)
          (matrixChartPolynomial b (matrixChartEntry Q.g none)) := by
    have htime := centered_chart_section_time (U := Q.g) (b := b)
      (u := (⟨T, ht.1⟩ : Q.g)) (a := a)
    calc
      Ideal.Quotient.mk I (g (MvPowerSeries.X none)) =
          Ideal.Quotient.mk I (a (matrixChartPolynomial b (matrixChartEntry Q.g none))) :=
        congrArg (Ideal.Quotient.mk I) hg
      _ = Ideal.Quotient.mk I (δ (matrixChartPolynomial b (matrixChartEntry Q.g none))) :=
        congrArg (Ideal.Quotient.mk I) htime.symm
      _ = algebraMap (MvPolynomial ι ℂ) (B ⧸ I)
          (matrixChartPolynomial b (matrixChartEntry Q.g none)) := rfl
  exact ⟨n, hn_pos,
    hpow (C := B ⧸ I) (z := Ideal.Quotient.mk I (g (MvPowerSeries.X none))) ha P hscalar⟩

end BMSZ.Theory.LeviExtension.Effective
