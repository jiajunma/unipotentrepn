import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.ChartLayerSigned
import CombUnipotent.LeviExtension.UniformExponent
import CombUnipotent.LeviExtension.SpreadLayerRank
import CombUnipotent.LeviExtension.SliceFamilyBases

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open BMSZ.Orbit.Isotropic BMSZ.Theory.LeviExtension.CompactBase
open BMSZ.Analysis.SectionTen.Moment
open BMSZ.AC LaurentPolynomial
open scoped Classical TensorProduct
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Type} [AddCommGroup M] [Module (MvPolynomial ι ℂ) M]
open BMSZ.Analysis.SectionTen.Moment.OrbitFibre.Polarized
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 430000
variable {ξ : Kind} {xs : DualPart} {j : ℕ} {E : Submodule ℂ V}
    {T : End ℂ V}

/-- Read the generic ranks from a coefficient test at compatible fitted points. -/
theorem slice_family_read
    [Module.Finite (MvPolynomial ι ℂ) M]
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hsize : 2 ≤ xs.sum)
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType C ξ.dual 0)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (D : ILS)
    (J : Ideal (MvPolynomial ι ℂ)) [J.IsPrime]
    (s : MvPolynomial ι ℂ)
    (hJ : J = principalEquations (signedValue (ys := (doubledOrbit ξ xs j)) (D := D) b) s)
    (n : ℕ) (c : ℤ)
    (hread : ∀ (T : End ℂ V)
    (ht : T ∈ C.p) (hc : HasColumns T (doubledOrbit ξ xs j)) (hf : Fits C T D),
    ∃ (r : ℕ)
    (w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (Fin r → ℂ))
    (p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p))
    (W : Fin r → MvPolynomial ι ℂ)
    (g : MvPowerSeries (Option (Fin r)) ℂ →ₐ[ℂ] (image_completion T (momentDescent xs j) (finrank ℂ ↥E) b)),
    (∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x ) ∧
    linear_model b w p W ∧
    (∀ i, g (MvPowerSeries.X (some i)) = (image_class T (momentDescent xs j) (finrank ℂ ↥E) b) (W i)) ∧
    ∀ d : ℕ → ℕ,
    completedLayerBases M b T ht (momentDescent xs j) (finrank ℂ ↥E) (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E])) n r g d →
    ((∑ i ∈ Finset.range n, d i : ℕ) : ℤ) = c) :
    ((∑ i ∈ Finset.range n, componentRank (MvPolynomial ι ℂ ⧸ J) M (matrixChartPolynomial b (matrixChartEntry C.g none)) (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E])) i : ℕ) : ℤ) = c := by
  obtain ⟨T, ht, hc, hf, hchart⟩ :=
    slice_family_bases (M := M) h hp hsize hk hr b D J s hJ n
  obtain ⟨r, w, p, W, g, hw₁, hw, hg, hvalue⟩ := hread T ht hc hf
  exact hvalue
    (componentRank (MvPolynomial ι ℂ ⧸ J) M
      (matrixChartPolynomial b (matrixChartEntry C.g none))
      (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E])))
    (hchart r w p W hw₁ hw g hg)

end BMSZ.Theory.LeviExtension.Effective
