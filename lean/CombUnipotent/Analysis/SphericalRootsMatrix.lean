import CombUnipotent.Analysis.SphericalRootsWeights

/-! # Positive-root minors and conjugation by the torus -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Real Matrix

variable {n z : ℕ}

def frame (n z : ℕ) : Matrix (Index n z) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = Sum.inl j then 1 else 0

abbrev Full (n z : ℕ) := Matrix (Index n z) (Index n z) ℝ

def principal (M : Full n z) : Matrix (Fin n) (Fin n) ℝ :=
  M.submatrix Sum.inl Sum.inl

def Preserves (M : Full n z) : Prop :=
  ∀ i j, M (.inr i) (.inl j) = 0

theorem frame_right (M : Full n z) (i : Index n z) (j : Fin n) :
    (M * frame n z) i j = M i (.inl j) := by
  simp only [Matrix.mul_apply,frame,Matrix.of_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem frame_left (M : Matrix (Index n z) (Fin n) ℝ) (i j : Fin n) :
    ((frame n z)ᵀ * M) i j = M (.inl i) j := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,frame,Matrix.of_apply,ite_mul,one_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem frame_unit : (frame n z)ᵀ * frame n z = 1 := by
  ext i j
  rw [frame_left]
  simp [frame,Matrix.one_apply]

theorem principal_eq (M : Full n z) :
    (frame n z)ᵀ * (M * frame n z) = principal M := by
  ext i j
  rw [frame_left,frame_right]
  rfl

theorem Preserves.stable {M : Full n z} (h : Preserves M) :
    M * frame n z = frame n z * principal M := by
  ext i j
  rw [frame_right,Matrix.mul_apply]
  cases i with
  | inl i => simp [frame,principal,ite_mul]
  | inr i => rw [h i j]; simp [frame]

theorem eval_cont (i j : Index n z) : Continuous (fun M : Full n z ↦ M i j) :=
  continuous_apply_apply (ρ := fun _ _ ↦ ℝ) i j

theorem principal_cont : Continuous (principal (n := n) (z := z)) := by
  apply continuous_matrix
  intro i j
  exact eval_cont (.inl i) (.inl j)

theorem principal_diag (d : Index n z → ℝ) :
    principal (diagonal d) = diagonal (fun i ↦ d (.inl i)) :=
  Matrix.submatrix_diagonal _ _ Sum.inl_injective

theorem principal_conj (M : Full n z) (d : Index n z → ℝ) :
    (principal (diagonal (fun i ↦ exp (-d i)) * M * diagonal (fun i ↦ exp (d i)))).det =
      (principal M).det := by
  have h : principal (diagonal (fun i ↦ exp (-d i)) * M * diagonal (fun i ↦ exp (d i))) =
      diagonal (fun i ↦ exp (-d (.inl i))) * principal M * diagonal (fun i ↦ exp (d (.inl i))) := by
    ext i j
    simp only [principal,submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [h,det_mul,det_mul,det_diagonal,det_diagonal,mul_right_comm,← Finset.prod_mul_distrib]
  simp only [← exp_add,neg_add_cancel,exp_zero,Finset.prod_const_one,one_mul]

theorem compact_det {M : Full n z} (ho : Mᵀ * M = 1) (hp : Preserves M) :
    |(principal M).det| = 1 := by
  have e := VolumeFrame.isometry _ ho (frame n z)
  rw [hp.stable,VolumeFrame.change] at e
  have h := VolumeFrame.ortho (frame n z) frame_unit
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  apply mul_right_cancel₀ h.ne'
  rw [e,one_pow,one_mul]

variable {R : Signature} (o : Order R n)

theorem ambient_smul (c : ℝ) (t : Coord R.rank) (i : Index n z) :
    ambient o z (c • t) i = c * ambient o z t i := by
  rcases i with i | (i|i) <;> simp [ambient,w_smul]

theorem gap (i : Fin n ⊕ Fin z) (j : Fin n) :
    0 < ambient o z (height R) (.inl j) - ambient o z (height R) (.inr i) := by
  cases i with
  | inl i => simpa only [ambient,sub_neg_eq_add] using add_pos (w_pos o j) (w_pos o i)
  | inr i => simpa only [ambient,sub_zero] using w_pos o j

end BMSZ.Analysis.Positive.ClassicalRoots
