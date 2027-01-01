import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.ChartLayerSigned
import CombUnipotent.LeviExtension.UniformExponent
import CombUnipotent.LeviExtension.SpreadLayerRank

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
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 470000

/-- A fixed unshifted power annihilates the special fibre in every fitted chart. -/
theorem slice_uniform_chart
    (ht : T ∈ Q.p)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (n : ℕ)
    (hpow : (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E])) ^ n ≤ RingHom.ker (laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)).toRingHom ⊔ Ideal.span {(matrixChartPolynomial b (matrixChartEntry Q.g none))})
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
    (Ideal.map (algebraMap (MvPolynomial ι ℂ) (B ⧸ I))
        (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ E]))) ^ n •
        (⊤ : Submodule (B ⧸ I) (((B ⧸ I) ⊗[MvPolynomial ι ℂ] ↥P) ⧸
          (Ideal.Quotient.mk I (g (MvPowerSeries.X none)) • (⊤ : Submodule (B ⧸ I) ((B ⧸ I) ⊗[MvPolynomial ι ℂ] ↥P))))) = ⊥ := by
  let B := image_completion T (momentDescent xs j) (finrank ℂ E) b
  let I := cartan_equations T (momentDescent xs j) (finrank ℂ E) b
  let a := image_class T (momentDescent xs j) (finrank ℂ E) b
  let δ := a.comp (centeredChartShift b (⟨T, ht.1⟩, 0))
  letI : Algebra (MvPolynomial ι ℂ) (B ⧸ I) :=
    ((Ideal.Quotient.mk I).comp δ.toRingHom).toAlgebra
  letI : Module (MvPolynomial ι ℂ) (B ⧸ I) := Algebra.toModule
  have hscalar :
      Ideal.Quotient.mk I (g (MvPowerSeries.X none)) =
        algebraMap (MvPolynomial ι ℂ) (B ⧸ I)
          (matrixChartPolynomial b (matrixChartEntry Q.g none)) := by
    calc
      Ideal.Quotient.mk I (g (MvPowerSeries.X none)) =
          Ideal.Quotient.mk I
            (a (matrixChartPolynomial b (matrixChartEntry Q.g none))) :=
        congrArg (Ideal.Quotient.mk I) hg
      _ = Ideal.Quotient.mk I
            ((a.comp (centeredChartShift b ((⟨T, ht.1⟩ : Q.g), 0)))
              (matrixChartPolynomial b (matrixChartEntry Q.g none))) := by
        exact congrArg (Ideal.Quotient.mk I)
          (centered_chart_section_time (U := Q.g) (b := b)
            (u := (⟨T, ht.1⟩ : Q.g)) (a := a)).symm
      _ = algebraMap (MvPolynomial ι ℂ) (B ⧸ I)
            (matrixChartPolynomial b (matrixChartEntry Q.g none)) := by
        rfl
  exact uniform_coordinate (C := B ⧸ I) ha hpow P hscalar

end BMSZ.Theory.LeviExtension.Effective
