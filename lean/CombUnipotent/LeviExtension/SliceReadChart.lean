import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.ChartLayerSigned
import CombUnipotent.LeviExtension.UniformExponent
import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.SliceUniformChart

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

/-- Turn the local orbit coefficient rule into a test of the global special layers. -/
theorem slice_read_chart
    (ht : T ∈ Q.p)
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hb : output hE.adapted.space (momentDescent xs j) ≤ Module.annihilator (Poly (middle Q E)) N)
    {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℂ) M] [Module (laurentRing hE s N) M]
      (ha : ∀ a : MvPolynomial ι ℂ, ∀ x : M, a • x =
        (laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)).toRingHom a • x)
      (P : Submodule (MvPolynomial ι ℂ) M)
    (n : ℕ)
    (hpow : (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E])) ^ n ≤ RingHom.ker (laurentCartanAction hE s N Q.g b hs (fun _ h ↦ h.1)).toRingHom ⊔ Ideal.span {(matrixChartPolynomial b (matrixChartEntry Q.g none))})
    (c : ℤ)
    (hu :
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
          ∀ (K : Ideal (B ⧸ I)) (n : ℕ) (d : ℕ → ℕ),
          (let T₀ := (B ⧸ I) ⊗[MvPolynomial ι ℂ] ↥P
           K ^ n • (⊤ : Submodule (B ⧸ I)
              (T₀ ⧸ (Ideal.Quotient.mk I (g (MvPowerSeries.X none)) •
                (⊤ : Submodule (B ⧸ I) T₀)))) = ⊥) →
          let q := (Ideal.Quotient.mk I).comp g.toRingHom
          (∀ j < n, Nonempty (affine_layer_basis ↥P
            ((Ideal.Quotient.mk I).comp δ.toRingHom) (q.comp (orbit_section (Fin r)).toRingHom)
            (Ideal.Quotient.mk I (g (MvPowerSeries.X none))) K j (d j))) →
          ((∑ i ∈ Finset.range n, d i : ℕ) : ℤ) = c) :
    ∃ (r : ℕ)
    (w : ↥(orbit_directions Q T ⊓ Q.p) ≃ₗ[ℂ] (Fin r → ℂ))
    (p : Q.g × ℂ →ₗ[ℂ] ↥(orbit_directions Q T ⊓ Q.p))
    (W : Fin r → MvPolynomial ι ℂ)
    (g : MvPowerSeries (Option (Fin r)) ℂ →ₐ[ℂ] (image_completion T (momentDescent xs j) (finrank ℂ ↥E) b)),
    (∀ x : ↥(orbit_directions Q T ⊓ Q.p), p (⟨x.val, x.prop.2.1⟩, 0) = x ) ∧
    linear_model b w p W ∧
    (∀ i, g (MvPowerSeries.X (some i)) = (image_class T (momentDescent xs j) (finrank ℂ ↥E) b) (W i)) ∧
    ∀ d : ℕ → ℕ,
    completedLayerBases ↥P b T ht (momentDescent xs j) (finrank ℂ ↥E) (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E])) n r g d →
    ((∑ i ∈ Finset.range n, d i : ℕ) : ℤ) = c := by
  obtain ⟨r, g, w, p, W, hp1, hp2, hlin, hfin, hg, hW, hrest⟩ := hu
  obtain ⟨htime, hcoeff⟩ := hrest
  refine ⟨r, w, p, W, g, hp1, hlin, hW, ?_⟩
  intro d hbas
  have hK := slice_uniform_chart (M := M) (s := s) (N := N) (hE := hE)
    (b := b) (ξ := ξ) (xs := xs) (j := j) ht hs n hpow ha P g hg
  let I₀ := layerSupportIdeal b
    (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E])
  let readCoefficient := chart_layer_coefficient (xs := momentDescent xs j) (T := T)
    (M := M) hE s N b hs P ha ht hb I₀ n r g hg c
  have hread := readCoefficient (fun d0 ↦ hcoeff _ n d0 hK)
  exact hread d hbas

end BMSZ.Theory.LeviExtension.Effective
