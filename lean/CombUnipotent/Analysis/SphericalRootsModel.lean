import CombUnipotent.Analysis.SphericalRootsMatrix

/-! # Positive root block and its modular determinant by torus contraction -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Matrix MeasureTheory Filter Topology

variable {R : Signature} {n z : ℕ} {o : Order R n}
  {G : Type*} [Group G] [TopologicalSpace G] {B K : Subgroup G}
  {C : Triangular.Chart B (w o)}

/-- Structural matrix data in an orthonormal adjoint weight basis. The
positive-root columns and all minors needed below are read off from this basis. -/
structure Model {o : Order R n} (C : Triangular.Chart B (w o)) (K : Subgroup G) (z : ℕ) where
  rep : G →* Full n z
  cont : Continuous rep
  compact : ∀ k : K, (rep k)ᵀ * rep k = 1
  diagonal : ∀ t, rep (C.axis t : G) = Matrix.diagonal (fun i ↦ exp (ambient o z t i))

def axis (C : Triangular.Chart B (w o)) (t : Coord R.rank) : G := C.axis t

def ray (C : Triangular.Chart B (w o)) (s : ℝ) := axis C (s • height R)

namespace Model
variable (M : Model C K z)

theorem inverse (t : Coord R.rank) :
    M.rep (axis C t)⁻¹ = Matrix.diagonal (fun i ↦ exp (-ambient o z t i)) := by
  have h : M.rep (axis C t) * Matrix.diagonal (fun i ↦ exp (-ambient o z t i)) = 1 := by
    rw [axis,M.diagonal,diagonal_mul_diagonal]
    simp only [← exp_add,add_neg_cancel,exp_zero,diagonal_one]
  calc
    _ = M.rep (axis C t)⁻¹ * (M.rep (axis C t) * Matrix.diagonal (fun i ↦ exp (-ambient o z t i))) := by
      rw [h,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul]

theorem determinant (t : Coord R.rank) (x : G) :
    (principal (M.rep ((axis C t)⁻¹*x*axis C t))).det = (principal (M.rep x)).det := by
  rw [map_mul,map_mul,M.inverse,axis,M.diagonal,principal_conj]

theorem determinant_rev (t : Coord R.rank) (x : G) :
    (principal (M.rep (axis C t*x*(axis C t)⁻¹))).det = (principal (M.rep x)).det := by
  have h := M.determinant t (axis C t*x*(axis C t)⁻¹)
  rwa [← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right,eq_comm] at h

theorem component (s : ℝ) (x : G) (i : Fin n ⊕ Fin z) (j : Fin n) :
    M.rep (ray C s*x*(ray C s)⁻¹) (.inr i) (.inl j) =
      exp (-(s * (ambient o z (height R) (.inl j) - ambient o z (height R) (.inr i)))) *
        M.rep x (.inr i) (.inl j) := by
  rw [ray,map_mul,map_mul,M.inverse,axis,M.diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,
    ambient_smul,ambient_smul,mul_right_comm,← exp_add]
  congr 2
  ring

theorem decay (i : Fin n ⊕ Fin z) (j : Fin n) : Tendsto
    (fun s : ℝ ↦ exp (-(s*(ambient o z (height R) (.inl j) - ambient o z (height R) (.inr i)))))
      atTop (𝓝 0) :=
  tendsto_exp_neg_atTop_nhds_zero.comp (Tendsto.atTop_mul_const (gap o i j) tendsto_id)

theorem positive_block (b : B) : Preserves (M.rep b) := by
  intro i j
  have hc := ((eval_cont (.inr i) (.inl j)).comp (M.cont.comp
    (continuous_subtypeVal (p := fun x ↦ x ∈ B)))).tendsto (C.axis (C.H b))
  have hu := hc.comp (contract o C b)
  have he := (decay (o := o) i j).mul hu
  rw [zero_mul] at he
  apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds he
  refine Eventually.of_forall fun s ↦ ?_
  have h := M.component s ((ray C s)⁻¹ * (b : G) * ray C s) i j
  rw [← mul_assoc,mul_inv_cancel_left,mul_inv_cancel_right] at h
  exact h

theorem positive_det (b : B) :
    (principal (M.rep b)).det = exp (∑ i, w o (C.H b) i) := by
  have h := (((principal_cont.comp M.cont).matrix_det.comp
    (continuous_subtypeVal (p := fun x ↦ x ∈ B))).tendsto _).comp (contract o C b)
  have he : (principal (M.rep b)).det = (principal (M.rep (C.axis (C.H b) : G))).det := by
    apply tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds h
    exact Eventually.of_forall fun s ↦ (M.determinant _ _).symm
  rw [he,M.diagonal,principal_diag,Matrix.det_diagonal,exp_sum]
  rfl

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [SecondCountableTopology G] [LocallyCompactSpace B]

def adjoint : Adjoint B K R (axis C) (Index n z) (Fin n) where
  rep := M.rep
  orthogonal := M.compact
  wt := ambient o z
  table := table o z
  cartan := M.diagonal
  frame := frame n z
  unit := frame_unit
  block b := principal (M.rep b)
  stable b := (M.positive_block b).stable
  modulus b := by rw [M.positive_det,abs_of_pos (exp_pos _),modulus o C,sum]

def positive : M.adjoint.PositiveRoots where
  mem t := (C.axis t).property
  wt := w o
  table := ordered o
  diag t := by
    change principal (M.rep (C.axis t : G)) = _
    rw [M.diagonal,principal_diag]
    rfl

end Model
end BMSZ.Analysis.Positive.ClassicalRoots
