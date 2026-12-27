import CombUnipotent.Analysis.OpenCellCompactWalCompression

/-! # A uniform bound on compactly normalized compressed determinants -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Compact.Wallach
open MeasureTheory Filter Topology Real
open scoped Classical Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

def squeeze (x : ι → ℝ) := Real.exp ∘ (-upside x)
def residual (x : ι → ℝ) := Real.exp ∘ (-upside x + x)

theorem squeeze_axial (x : ι → ℝ) :
    diagonal (squeeze x) * axial x = diagonal (residual x) := by
  unfold axial
  rw [diagonal_mul]
  congr 1
  funext i
  simp [squeeze,residual,Real.exp_add]

theorem squeezed_det (x : ι → ℝ) (A K B : M) (h : A*K = 1) (u : ι → ℝ) :
    ‖(A * (diagonal (squeeze x) * K * (1-diagonal u) +
      diagonal (residual x) * B * diagonal u)).det‖ =
      exp (-(∑ i, upside x i)) * ‖compress (A*axial x*B) u‖ := by
  have he : K * (1-diagonal u + A*axial x*B*diagonal u) =
      K*(1-diagonal u) + axial x*B*diagonal u := by
    rw [mul_add,← mul_assoc K _ (diagonal u),← mul_assoc K _ B,← mul_assoc K _ (axial x),
      mul_eq_one_comm.mp h,one_mul]
  rw [← squeeze_axial, mul_assoc (diagonal (squeeze x)) K,
    mul_assoc (diagonal (squeeze x) * axial x),mul_assoc (diagonal (squeeze x)) (axial x),
    ← mul_add,← mul_assoc (axial x),← he]
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_mul K,← mul_assoc,← mul_assoc,
    mul_right_comm _ _ K.det,← Matrix.det_mul,h,Matrix.det_one,one_mul,norm_mul]
  change ‖(axial (-upside x)).det‖ * _ = _
  rw [det_axial,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  simp only [Pi.neg_apply,Finset.sum_neg_distrib,compress]

omit [DecidableEq ι] [Fintype ι] in
theorem in_cube (x : ι → ℝ) : squeeze x ∈ Set.Icc (0 : ι → ℝ) 1 ∧
    residual x ∈ Set.Icc (0 : ι → ℝ) 1 ∧ selection x ∈ Set.Icc (0 : ι → ℝ) 1 := by
  refine ⟨⟨fun i ↦ (exp_pos _).le,fun i ↦ exp_le_one_iff.mpr ?_⟩,
    ⟨fun i ↦ (exp_pos _).le,fun i ↦ exp_le_one_iff.mpr ?_⟩,?_,?_⟩
  · exact neg_nonpos.mpr (le_max_right _ _)
  · change -max (x i) 0 + x i ≤ 0
    linarith [le_max_left (x i) 0]
  · intro i
    simp [selection]; split <;> norm_num
  · intro i
    simp [selection]; split <;> norm_num

theorem uniform (K : Set M) (hK : IsCompact K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A ∈ K, ∀ A' ∈ K, ∀ B ∈ K, A*A'=1 →
      ∀ x y : ι → ℝ, ‖compress (A*axial x*B) (selection y)‖ ≤ C * exp (∑ i, upside x i) := by
  let T := Set.Icc (0 : ι → ℝ) 1
  have ht : IsCompact T := isCompact_Icc
  let F : (M × M × M) × (ι → ℝ) × (ι → ℝ) × (ι → ℝ) → ℝ := fun z ↦
    ‖(z.1.1 * (diagonal z.2.1 * z.1.2.1 * (1-diagonal z.2.2.2) +
      diagonal z.2.2.1 * z.1.2.2 * diagonal z.2.2.2)).det‖
  have hF : Continuous F := by
    unfold F diagonal
    fun_prop
  obtain ⟨C,hC⟩ := ((hK.prod (hK.prod hK)).prod (ht.prod (ht.prod ht))).bddAbove_image hF.continuousOn
  refine ⟨max C 1,le_max_right _ _,fun A hA A' hA' B hB he x y ↦ ?_⟩
  have hb : F ((A,A',B),squeeze x,residual x,selection y) ≤ max C 1 :=
    le_max_of_le_left (hC (Set.mem_image_of_mem _
      ⟨⟨hA,hA',hB⟩,(in_cube x).1,(in_cube x).2.1,(in_cube y).2.2⟩))
  dsimp only [F] at hb
  rw [squeezed_det x A A' B he,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_comm] at hb
  exact hb

end BMSZ.Analysis.OpenCell.Compact.Wallach
