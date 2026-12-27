import CombUnipotent.Analysis.OpenCellCompactWalMass

/-! # The positive weight isotropic plane and its projection -/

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

def test : I → ℝ := signs H (fun _ ↦ 1)

def projector : Module.End ℂ V :=
  H.D.b.constr ℂ fun i ↦ (selection (test H) i : ℂ) • H.D.b i

def plus : Submodule ℂ V := (projector H).range

omit [FiniteDimensional ℂ V] in
theorem projector_basis (i) :
    projector H (H.D.b i) = (selection (test H) i : ℂ) • H.D.b i := by
  simp [projector]

omit [FiniteDimensional ℂ V] in
theorem to_matrix :
    LinearMap.toMatrix H.D.b H.D.b (projector H) = diagonal (selection (test H)) := by
  ext i j
  rw [LinearMap.toMatrix_apply,projector_basis,map_smul]
  by_cases h : i = j
  · subst j
    simp [diagonal]
  simp [diagonal,h]

omit [FiniteDimensional ℂ V] in
theorem idemp : LinearMap.IsProj (plus H) (projector H) := by
  refine ⟨fun x ↦ LinearMap.mem_range_self _ x,?_⟩
  have h : projector H * projector H = projector H := by
    apply H.D.b.ext
    intro i
    rw [mul_apply_eq_comp,projector_basis,map_smul,projector_basis]
    by_cases e : 0 < test H i <;> simp [selection,e]
  rintro _ ⟨y,rfl⟩
  exact DFunLike.congr_fun h y

theorem dim_plus : Module.finrank ℂ (plus H) = R.copies * R.rank := by
  have h := (idemp H).trace
  rw [LinearMap.trace_eq_matrix_trace ℂ H.D.b,to_matrix,Matrix.trace] at h
  simp only [Matrix.diag_apply,diagonal,Matrix.diagonal_apply_eq,selection,test,signs] at h
  erw [H.spectrum.enum.sum_comp (fun j ↦
    (↑(if 0 < Weights.axis (fun _ ↦ 1) j then (1:ℝ) else 0) : ℂ))] at h
  norm_num [Fintype.sum_sum_type,Fintype.sum_prod_type,Weights.axis,Weights.pm] at h
  rw [Nat.mul_comm]
  exact_mod_cast h.symm

end BMSZ.Analysis.OpenCell.Compact.Wallach
