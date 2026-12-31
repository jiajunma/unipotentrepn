import CombUnipotent.LeviExtension.ChartParameterFormula
import CombUnipotent.LeviExtension.FibreLayerFamily
import CombUnipotent.Orbit.Eigenflag.OrbitAxes
import CombUnipotent.LeviExtension.ChartLayerLattice

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct
variable {V G : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Group G]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    (N : Type) [AddCommGroup N] [Module (Poly (middle Q E)) N]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hx : Mixed.OnSlice hE.adapted.space N)
    {xs : DualPart} {T : End ℂ V}
    {M : Type} [AddCommGroup M] [Module (laurentRing hE s N) M]
    [Module (MvPolynomial ι ℂ) M] (P : Submodule (MvPolynomial ι ℂ) M)
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 300000

/-- Read the completed layers by the coefficient rule on the Cartan quotient. -/
theorem chart_layer_coefficient
    (h : ∀ (f : MvPolynomial ι ℂ) (x : M), f • x = (laurentCartanAction hE s N Q.g b hx (fun _ h ↦ h.1)) f • x)
    (ht : T ∈ Q.p)
    (hk : output hE.adapted.space xs ≤ Module.annihilator (Poly (middle Q E)) N)
    (I : Ideal (MvPolynomial ι ℂ)) (n : ℕ)
    (r : ℕ) (g : MvPowerSeries (Option (Fin r)) ℂ →ₐ[ℂ] image_completion T xs (finrank ℂ E) b)
    (hg : g (MvPowerSeries.X none) = image_class T xs (finrank ℂ E) b (matrixChartPolynomial b (matrixChartEntry Q.g none))) (c : ℤ) :
    let B := image_completion T xs (finrank ℂ E) b
    let J := cartan_equations T xs (finrank ℂ E) b
    let δ := (image_class T xs (finrank ℂ E) b).comp (centeredChartShift b (⟨T, ht.1⟩, 0))
    letI : Algebra (MvPolynomial ι ℂ) (B ⧸ J) := ((Ideal.Quotient.mk J).comp δ.toRingHom).toAlgebra
    letI : Module (MvPolynomial ι ℂ) (B ⧸ J) := Algebra.toModule
    let K := Ideal.map (algebraMap (MvPolynomial ι ℂ) (B ⧸ J)) I
    (∀ d : ℕ → ℕ,
      let q := (Ideal.Quotient.mk J).comp g.toRingHom
      (∀ i < n, Nonempty (affine_layer_basis ↥P
        ((Ideal.Quotient.mk J).comp δ.toRingHom) (q.comp (orbit_section (Fin r)).toRingHom)
        (Ideal.Quotient.mk J (g (MvPowerSeries.X none))) K i (d i))) →
      ((∑ i ∈ Finset.range n, d i : ℕ) : ℤ) = c) →
    ∀ d : ℕ → ℕ,
    let η := g.toRingHom.comp (orbit_section (Fin r)).toRingHom
    (
        letI : Algebra (MvPolynomial ι ℂ) B := δ.toRingHom.toAlgebra
        letI : Module (MvPolynomial ι ℂ) B := Algebra.toModule
        letI : Algebra (MvPowerSeries (Fin r) ℂ) B := η.toAlgebra
        ∀ i < n, Nonempty (Basis (Fin (d i)) (MvPowerSeries (Fin r) ℂ)
          (B ⊗[MvPolynomial ι ℂ] (Layer (QuotSMulTop (matrixChartPolynomial b (matrixChartEntry Q.g none)) ↥P) I i)))) →
      ((∑ i ∈ Finset.range n, d i : ℕ) : ℤ) = c := by
  dsimp only
  intro hu d hbas
  exact hu d (chart_layer_lattice (M := M) hE s N b hx P h ht hk I n d r g hg hbas)

end BMSZ.Theory.LeviExtension.Effective
