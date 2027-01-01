import CombUnipotent.LeviExtension.ChartLayerBases
import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.LeviExtension.SpreadLayerOpen
import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.UniformColumns
import CombUnipotent.LeviExtension.SliceSection
import CombUnipotent.Orbit.Eigenflag.CharacterFibre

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

/-- Every doubled point has an actual admissible central plane. -/
theorem slice_family_plane
    (h : Good ξ xs j)
    (hp : Partition (orthogonal ξ) xs)
    (hsize : 2 ≤ xs.sum)
    (hk : finrank ℂ ↥E = kappa ξ xs.sum j)
    (hr : RowType C ξ.dual 0)
    (ht : T ∈ C.p)
    (hc : HasColumns T (doubledOrbit ξ xs j)) :
    ∃ P : Submodule ℂ V, admissible C T (momentDescent xs j) (finrank ℂ ↥E) P := by
  classical
  rw [hk]
  obtain ⟨u⟩ := (central_planes_nonempty_finite (h.descent hp)
    (h.kappa_pos hp.sorted hsize) (h.kappa_ge hp.sorted) hr.sign ht.1 hc).1
  exact ⟨u.val, u.property⟩

end BMSZ.Theory.LeviExtension.Effective
