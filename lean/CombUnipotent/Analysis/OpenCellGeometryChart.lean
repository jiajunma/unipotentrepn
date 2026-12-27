import CombUnipotent.Analysis.OpenCellGeometry
import CombUnipotent.Analysis.SchwartzComplete

/-! # Matrix charts for the scalar Schwartz sections -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open scoped NNReal

variable {Z V : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The zeroth and n-th weight control the matrix height on any chart.
The auxiliary coordinates can also distinguish the sheets of a finite cover. -/
theorem weight (n : ℕ) :
    ∃ p : Seminorm ℂ (SchwartzMap Z ℂ), Continuous p ∧
      ∀ (f : SchwartzMap Z ℂ) z, ‖f z‖ * (1 + ‖z‖)^n ≤ p f := by
  let p (m : ℕ) := SchwartzMap.seminorm ℂ m 0 (E := Z) (F := ℂ)
  have hp (m) : Continuous (p m) := (schwartz_withSeminorms ℂ Z ℂ).continuous_seminorm (m,0)
  let c : ℝ≥0 := ⟨2^n,by positivity⟩
  refine ⟨c • (p 0 + p n),continuous_const.mul ((hp 0).add (hp n)),fun f z ↦ ?_⟩
  have he : (1 + ‖z‖)^n ≤ 2^n * (1 + ‖z‖^n) := by
    calc
      _ ≤ (2 * max 1 ‖z‖)^n := pow_le_pow_left₀ (by positivity)
        (by linarith [le_max_left (1:ℝ) ‖z‖,le_max_right (1:ℝ) ‖z‖]) _
      _ ≤ _ := by
        rw [mul_pow,max_pow_of_nonneg zero_le_one (norm_nonneg _) n,one_pow]
        exact mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)) (by positivity)
  change _ ≤ 2^n * (p 0 f + p n f)
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_
  rw [mul_left_comm,mul_add,mul_one,mul_comm ‖f z‖]
  exact mul_le_mul_of_nonneg_left (add_le_add (SchwartzMap.norm_le_seminorm ℂ f z)
    (SchwartzMap.norm_pow_mul_le_seminorm ℂ f n z)) (by positivity)

variable {G F P X : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [IsTopologicalAddGroup F] [ContinuousConstSMul ℂ F]
  [AddCommGroup P] [Module ℂ P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  {ι : Type*} [Fintype ι]

/-- A finite list of scalar derivatives is represented by restrictions from
Euclidean Schwartz space. The lift of a section need not be unique. -/
theorem restriction_bound (A : G → V →L[ℝ] V)
    (q : P →L[ℂ] F) (hs : Function.Surjective q) (ho : IsOpenMap q)
    (D : ι → P →L[ℂ] SchwartzMap Z ℂ)
    (z : ι → G → X → Z) (hz : ∀ i g x, ‖A g‖ ≤ ‖z i g x‖)
    (v : ι → G → X → F → ℂ)
    (he : ∀ i g x f, v i g x (q f) = D i f (z i g x)) (n : ℕ) :
    ∃ p : Seminorm ℂ F, Continuous p ∧
      ∀ i g x f, ‖v i g x f‖ ≤ p f * (height A g ^ n)⁻¹ := by
  obtain ⟨b,hb,h⟩ := weight (Z := Z) n
  let s (i : ι) := b.comp (D i).toLinearMap
  let r := Finset.univ.sup s
  have hr : Continuous r := Seminorm.continuous_finsetSup
    (fun i _ ↦ hb.comp (D i).continuous)
  refine ⟨_,TensorQuotient.continuous_push q hs ho hr,fun i g x f ↦ ?_⟩
  rw [← div_eq_mul_inv,le_div_iff₀ (pow_pos (height_pos _ _) _)]
  apply TensorQuotient.push_le
  intro w hw
  change q w = f at hw
  rw [← hw,he]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (height_pos _ _).le (add_le_add le_rfl (hz i g x)) n)
    (norm_nonneg _)).trans ((h _ _).trans ?_)
  exact (Finset.le_sup (f := s) (Finset.mem_univ i) : s i ≤ r) w

end BMSZ.Analysis.OpenCell.Induction
