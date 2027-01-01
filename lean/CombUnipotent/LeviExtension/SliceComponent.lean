import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceTranslated
import CombUnipotent.LeviExtension.SliceKernel
import CombUnipotent.LeviExtension.SliceFormal
import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.Orbit.Eigenflag.ImageCompletion
import CombUnipotent.Orbit.Eigenflag.OrbitAxes
import CombUnipotent.LeviExtension.LayerSupportKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : End ℂ V} {ys : DualPart}
    {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α]
    {b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {a c : ι → TrivSqZeroExt ℂ ℂ}
    {p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p)}
    {w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ)}
    {W : α → MvPolynomial ι ℂ}
    {d : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V}
    {j : End ℂ V →ₗ[ℂ] (C.g × ℂ)}
    {u : α → TrivSqZeroExt ℂ ℂ}
    {Z : Set (C.g × ℂ)}
    {xs : DualPart} {k : ℕ} {P : Submodule ℂ V}
set_option maxHeartbeats 2800000

/-- The component equations act by zero on the reduced image ring. -/
theorem slice_component
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (hP : admissible C T xs k P)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (hd : ∀ x, d x ∈ C.k ∧ ⁅d x, T⁆ = x.val)
    (f : MvPolynomial ι ℂ)
    (hF : near_zero w (fun x ↦ MvPolynomial.aeval (b (signedPath T d j x + (⟨T, ht.1⟩, (0 : ℂ)))) f = 0)) :
    ((image_class T xs k b).comp (centeredChartShift b (⟨T, ht.1⟩, 0))) f ∈ (layerSupportIdeal b ys).map ((image_class T xs k b).comp (centeredChartShift b (⟨T, ht.1⟩, 0))).toRingHom := by
  rw [slice_translated (b := b) (xs := xs) (k := k) (ys := ys) ht]
  refine slice_kernel (b := b) (xs := xs) (k := k) (ys := ys)
    ht hc hp hw hP (centeredChartShift b (⟨T, ht.1⟩, 0) f) ?_
  exact slice_formal ht hc hp hw hj hd f hF

end BMSZ.Theory.LeviExtension.Effective
