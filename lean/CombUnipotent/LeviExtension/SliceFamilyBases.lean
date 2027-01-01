import CombUnipotent.LeviExtension.ChartLayerBases
import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.LeviExtension.SpreadLayerOpen
import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.UniformColumns
import CombUnipotent.LeviExtension.SliceSection
import CombUnipotent.Orbit.Eigenflag.CharacterFibre
import CombUnipotent.LeviExtension.SliceLayerBases
import CombUnipotent.LeviExtension.SliceFamilySelect
import CombUnipotent.LeviExtension.SliceFamilyPlane
import CombUnipotent.LeviExtension.SliceFamilyPath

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

/-- At a suitable fitted point every compatible chart reads off the component ranks. -/
theorem slice_family_bases
    [Module.Finite (MvPolynomial ι ℂ) M]
    (h : Good ξ xs j) (hp : Partition (orthogonal ξ) xs) (hsize : 2 ≤ xs.sum)
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType C ξ.dual 0)
    (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (D : ILS)
    (J : Ideal (MvPolynomial ι ℂ)) [J.IsPrime]
    (s : MvPolynomial ι ℂ)
    (hJ : J = principalEquations (signedValue (ys := (doubledOrbit ξ xs j)) (D := D) b) s)
    (n : ℕ) :
    ∃ (T : End ℂ V)
    (ht : T ∈ C.p), HasColumns T (doubledOrbit ξ xs j) ∧ Fits C T D ∧
    ∀ (r : ℕ)
    (w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (Fin r → ℂ))
    (p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p))
    (W : Fin r → MvPolynomial ι ℂ)
    (hw₁ : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (g : MvPowerSeries (Option (Fin r)) ℂ →ₐ[ℂ] (image_completion T (momentDescent xs j) (finrank ℂ ↥E) b))
    (hg : ∀ i, g (MvPowerSeries.X (some i)) = (image_class T (momentDescent xs j) (finrank ℂ ↥E) b) (W i)),
    completedLayerBases M b T ht (momentDescent xs j) (finrank ℂ ↥E) (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E])) n r g (componentRank (MvPolynomial ι ℂ ⧸ J) M (matrixChartPolynomial b (matrixChartEntry C.g none)) (layerSupportIdeal b (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E]))) := by
  classical
  obtain ⟨R, hR, hu⟩ := slice_layer_bases (M := M) b
    (glInduce (orthogonal ξ.dual) (momentDescent xs j) [finrank ℂ ↥E]) J n
  obtain ⟨T, ht, hc, hf, hs, hR0⟩ :=
    slice_family_select b (doubledOrbit ξ xs j) D J s hJ R hR
  refine ⟨T, ht, hc, hf, ?_⟩
  intro r w p W hw₁ hw g hg
  obtain ⟨P, hP⟩ := slice_family_plane (E := E) h hp hsize hk hr ht hc
  obtain ⟨j0, hj0⟩ := slice_section C
  obtain ⟨d, hd⟩ := orbit_chart_lift C T ht
  refine hu T ht (uniform_columns h hp hsize hk hc) (momentDescent xs j)
    (finrank ℂ ↥E) P hP r w p W hw₁ hw g hg j0 d hj0 hd ?_ hR0
  intro f hfJ
  rw [hJ] at hfJ
  exact slice_family_path ht hc hf hj0 (fun x ↦ (hd x).1) s f hfJ hs

end BMSZ.Theory.LeviExtension.Effective
