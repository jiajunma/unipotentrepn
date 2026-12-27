import CombUnipotent.Analysis.OpenCellCompactWalUniform

/-! # The native Cartan basis and its exponential diagonal -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Compact.Wallach
open MeasureTheory Filter Topology Real RootDensity ClassicalSpace Polar Polar.Lie
open BMSZ.Analysis.Positive.ClassicalRoots
open scoped Classical Matrix Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  (H : Seed C R) (hn : M.Native)

local notation "I" => Fin (Module.finrank ℂ V)
def entries : G →* Matrix I I ℂ :=
  (LinearMap.toMatrixAlgEquiv H.D.b).toMonoidHom.comp (op M)

include hn in
theorem continuous : Continuous (entries M H) := by
  let L := (((matrices C).symm.toLinearMap).comp
    (LinearMap.id : (Mat V) →ₗ[ℝ] Mat V))
  let P := (LinearMap.toMatrixAlgEquiv H.D.b).restrictScalars ℝ
  have he : entries M H = (P.toLinearMap.comp L) ∘ mat M := by
    ext g
    simp [L,entries,P,mat]
  rw [he]
  exact (P.toLinearMap.comp L).continuous_of_finiteDimensional.comp (mat_cont M hn)

def signs (t : Coord R.rank) (i : I) := Weights.axis t (H.spectrum.enum i)

omit [FiniteDimensional ℂ V] in
theorem entries_torus (t) : entries M H (H.radial M t) = axial (signs H t) := by
  change LinearMap.toMatrix H.D.b H.D.b (op M (H.radial M t)) = _
  rw [Lie.Basis.op_radial]
  ext i j
  rw [LinearMap.toMatrix_apply,H.scale_basis,map_smul]
  by_cases h : i=j
  · subst j
    simp [Seed.weight,axial,diagonal,signs]
  simp [axial,diagonal,h]

omit [FiniteDimensional ℂ V] in
theorem all_signs (t) :
    ∑ i, upside (signs H t) i = (R.copies : ℝ) * BMSZ.Analysis.mass t := by
  unfold upside signs
  rw [show (∑ i, max (Weights.axis t (H.spectrum.enum i)) 0) =
      ∑ j, max (Weights.axis t j) 0 from
    H.spectrum.enum.sum_comp (fun j ↦ max (Weights.axis t j) 0)]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,Weights.axis,Weights.pm]
  simp [BMSZ.Analysis.mass,Finset.mul_sum]

end BMSZ.Analysis.OpenCell.Compact.Wallach
