import CombUnipotent.Analysis.HeisenbergStrong

/-!
# The opposite polarization cannot annihilate a nonzero Schwartz vector

For the same group law and central character, replacing -i by +i changes
the sign of the first-order system. Its only rapidly decreasing solution
in positive dimension is zero.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real Vacuum MeasureTheory

variable {l : ℕ}

def creation (v : Coord l) : Model l →L[ℂ] Model l :=
  position v + Complex.I • momentum v

theorem creation_apply (v : Coord l) (u : Model l) (x : Coord l) :
    creation v u x = (√2 : ℂ) * (fderiv ℝ u x v - (dot v x : ℂ) * u x) := by
  change position v u x + Complex.I * momentum v u x = _
  rw [position_apply,momentum_apply]
  linear_combination (√2 : ℂ) * (dot v x : ℂ) * u x * Complex.I_sq

theorem creation_strong (v : Coord l) (u : Model l) :
    deriv (fun t ↦ unitaryRho (qline v t) (wave u)) 0 +
      Complex.I • deriv (fun t ↦ unitaryRho (pline v t) (wave u)) 0 =
      wave (creation v u) := by
  rw [(position_strong _ _ _).deriv,(momentum_strong _ _ _).deriv,
    qline_zero,pline_zero,unitaryRho_wave,unitaryRho_wave,rho_one,rho_one,
    ← map_smul,← map_add]
  rfl

/-- A single creation operator has zero kernel in every coordinate direction. -/
theorem creation_injective (i : Fin l) (u : Model l) (hu : creation (axis i) u = 0) :
    u = 0 := by
  have h (x : Coord l) : fderiv ℝ u x (axis i) = (x i : ℂ) * u x := by
    have hx : creation (axis i) u x = 0 := by rw [hu]; rfl
    rw [creation_apply,axis_dot,mul_eq_zero] at hx
    exact sub_eq_zero.mp (hx.resolve_left (Complex.ofReal_ne_zero.mpr (by positivity)))
  ext x
  change u x = 0
  let f (t : ℝ) := (exp (exponent (x + t • axis i)) : ℂ) * u (x + t • axis i)
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have hd := ((exponent_ray x (axis i) t).exp.ofReal_comp).mul (along u x (axis i) t)
    convert hd using 1
    rw [h,axis_dot,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  have he (t : ℝ) : f t = (exp (exponent x) : ℂ) * u x := by
    have ht := is_const_of_deriv_eq_zero (f := f) (fun s ↦ (hf s).differentiableAt)
      (fun s ↦ (hf s).deriv) t 0
    simpa only [f,zero_smul,add_zero] using ht
  by_contra hu'
  let d := exp (exponent x) * ‖u x‖
  have hd : 0 < d := mul_pos (exp_pos _) (norm_pos_iff.mpr hu')
  have hd' (t : ℝ) : d * exp (-exponent (x + t • axis i)) ≤ bound u := by
    have hh := congrArg norm (he t)
    simp only [f,norm_mul,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le] at hh
    unfold d
    rw [← hh,mul_right_comm,← exp_add,add_neg_cancel,exp_zero,one_mul]
    exact SchwartzMap.norm_le_seminorm ℝ u _
  obtain ⟨t,ht⟩ := exists_gt (bound u / d + 1)
  let y := x + (t - x i) • axis i
  have hy : y i = t := by simp [y,axis]
  have ht' : t^2 ≤ ∑ j, y j ^ 2 := by
    rw [← hy]
    exact Finset.single_le_sum (f := fun j ↦ y j ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ i)
  have ht'' : bound u / d < exp (-exponent y) := by
    refine lt_of_lt_of_le ?_ (Real.add_one_le_exp _)
    unfold exponent
    nlinarith [sq_nonneg (t-1)]
  exact (hd' (t - x i)).not_gt (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp ht'')

theorem opposite_kernel (hl : 0 < l) (u : Model l) :
    (∀ i, creation (axis i) u = 0) ↔ u = 0 :=
  ⟨fun h ↦ creation_injective ⟨0,hl⟩ u (h _), by rintro rfl i; exact map_zero _⟩

/-- The vacuum characterization directly in terms of the unitary one-parameter groups. -/
theorem unitary_vacuum (u : Model l) :
    (∀ i, deriv (fun t ↦ unitaryRho (qline (axis i) t) (wave u)) 0 -
      Complex.I • deriv (fun t ↦ unitaryRho (pline (axis i) t) (wave u)) 0 = 0) ↔
      ∃ c : ℂ, u = c • vector l := by
  rw [← kernel_iff]
  simp_rw [infinitesimal_strong]
  have hi : Function.Injective (wave (l := l)) :=
    SchwartzMap.injective_toLp (p := 2) (by simp) volume
  exact forall_congr' (fun _ ↦ ⟨fun h ↦ hi (h.trans (map_zero wave).symm),
    fun h ↦ by rw [h,map_zero]⟩)

end BMSZ.Analysis.Heisenberg
