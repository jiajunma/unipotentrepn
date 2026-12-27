import CombUnipotent.Analysis.HeisenbergCotangent
import CombUnipotent.Analysis.HeisenbergTransport

/-! # Positivity of the Gaussian coefficient in a preserved polarization -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real MeasureTheory

variable {l : ℕ}

theorem volume_orthogonal (e : Coord l ≃L[ℝ] Coord l)
    (h : ∀ x, dot (e x) (e x) = dot x x) : MeasurePreserving e := by
  let F := Fourier.forget l
  let g := F.trans (e.trans F.symm)
  have hn (x : Fourier.E l) : ‖x‖^2 = dot (F x) (F x) := by
    rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_self_eq_norm_sq (_ : ℝ) |>.trans
      (by rw [Real.norm_eq_abs,sq_abs,pow_two]; rfl)
  have he (x) : F (g x) = e (F x) := by simp [g]
  let b : Fourier.E l ≃ₗᵢ[ℝ] Fourier.E l := ⟨g.toLinearEquiv,by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖g x‖^2 = _
    rw [hn,hn,he,h]⟩
  have hm : MeasurePreserving (F ∘ b ∘ F.symm) :=
    (Fourier.volume_forget _).comp (b.measurePreserving.comp
      ((Fourier.volume_forget _).symm F.toHomeomorph.toMeasurableEquiv))
  have hfg : F ∘ b ∘ F.symm = e := by
    funext x
    change F (g (F.symm x)) = e x
    rw [he,ContinuousLinearEquiv.apply_symm_apply]
  rwa [hfg] at hm

theorem gaussian_positive (x : Coord l) : 0 < ‖Vacuum.vector l x‖ := by
  rw [Vacuum.vector_apply,Complex.norm_real,Real.norm_eq_abs]
  exact abs_pos.mpr (mul_pos (normal_pos _) (exp_pos _)).ne'

theorem gaussian_abs (x : Coord l) : Vacuum.vector l x = (‖Vacuum.vector l x‖ : ℂ) := by
  rw [Vacuum.vector_apply,Complex.norm_real,Real.norm_of_nonneg
    (mul_pos (normal_pos _) (exp_pos _)).le]

theorem Cotangent.positive (A : Cotangent l) :
    ∃ b : ℝ, 0 < b ∧ pairing (A.lift.op (Vacuum.vector l)) (Vacuum.vector l) = b := by
  let u := A.op (Vacuum.vector l)
  let v := Vacuum.vector l
  have hint : Integrable (fun x ↦ ‖u x‖ * ‖v x‖) :=
    (u.memLp 2 (by norm_num) volume).norm.integrable_mul
      (v.memLp 2 (by norm_num) volume).norm
  refine ⟨_,integral_pos_of_integrable_nonneg_ne_zero (u.continuous.norm.mul v.continuous.norm)
    hint (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (x := 0)
      (mul_pos (gaussian_positive (A.base.symm 0)) (gaussian_positive 0)).ne',?_⟩
  rw [← integral_complex_ofReal,pairing]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change Vacuum.vector l (A.base.symm x) * star (Vacuum.vector l x) =
    ((‖Vacuum.vector l (A.base.symm x)‖ * ‖Vacuum.vector l x‖ : ℝ) : ℂ)
  rw [Complex.ofReal_mul,← gaussian_abs,← gaussian_abs,Vacuum.vector_apply x,
    Complex.star_def,Complex.conj_ofReal]


end BMSZ.Analysis.Heisenberg
