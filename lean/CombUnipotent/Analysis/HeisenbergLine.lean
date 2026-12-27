import CombUnipotent.Analysis.Heisenberg

/-!
# Line derivatives of the Gaussian and rigidity of the first-order system
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real Finset Vacuum

variable {l : ℕ}

theorem ray (x v : Coord l) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
  simpa using (((hasDerivAt_id' t).smul_const v).const_add x)

theorem along (u : Model l) (x v : Coord l) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u (x + s • v)) (fderiv ℝ u (x + t • v) v) t :=
  u.differentiableAt.hasFDerivAt.comp_hasDerivAt t (ray x v t)

theorem exponent_eq (x : Coord l) : exponent x = -(dot x x) / 2 := by
  simp only [exponent,dot,pow_two]

theorem exponent_ray (x v : Coord l) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exponent (x + s • v)) (-dot v (x + t • v)) t := by
  have hi := hasDerivAt_id' t
  have h := (((hi.mul_const (dot x v)).const_add (dot x x)).add
    (hi.mul ((hi.mul_const (dot v v)).const_add (dot v x)))).neg.div_const 2
  simp only [exponent_eq,add_dot,dot_add,smul_dot,dot_smul]
  convert h using 1
  · ext s
    simp only [Pi.neg_apply,Pi.add_apply,Pi.mul_apply]
    ring
  · rw [dot_comm x v]
    ring

theorem vector_derivative (v x : Coord l) :
    fderiv ℝ (vector l) x v = -(dot v x : ℂ) * vector l x := by
  have h := ((exponent_ray x v 0).exp.const_mul (normal l)).ofReal_comp
  have h' := along (vector l) x v 0
  simp only [vector_apply] at h'
  have he := h'.unique h
  simp only [zero_smul,add_zero,Complex.ofReal_mul,Complex.ofReal_neg] at he
  rw [he,vector_apply,Complex.ofReal_mul]
  ring

/-- An integrating factor on every radial line determines all values from
the value at zero. No division by the unknown solution is involved. -/
theorem determined (u : Model l)
    (hu : ∀ x v, fderiv ℝ u x v = -(dot v x : ℂ) * u x) (v : Coord l) :
    u v = (exp (exponent v) : ℂ) * u 0 := by
  let f (t : ℝ) := (exp (-exponent (0 + t • v)) : ℂ) * u (0 + t • v)
  have hf (t : ℝ) : HasDerivAt f 0 t := by
    have h := ((exponent_ray 0 v t).neg.exp.ofReal_comp).mul (along u 0 v t)
    convert h using 1
    rw [hu,neg_neg,Complex.ofReal_mul]
    ring
  have h := is_const_of_deriv_eq_zero (f := f) (fun t ↦ (hf t).differentiableAt)
    (fun t ↦ (hf t).deriv) 1 0
  simp only [f,one_smul,zero_smul,zero_add,exponent_eq,zero_dot,neg_zero,zero_div,exp_zero,
    Complex.ofReal_one,one_mul] at h
  rw [exponent_eq,← h,← mul_assoc,← Complex.ofReal_mul,← exp_add,add_neg_cancel,exp_zero,
    Complex.ofReal_one,one_mul]

theorem normal_pos (l : ℕ) : 0 < normal l := by unfold normal; positivity

theorem vector_nonzero (l : ℕ) : vector l ≠ 0 := by
  intro h
  have hz : vector l 0 = 0 := by rw [h]; rfl
  rw [vector_apply] at hz
  exact Complex.ofReal_ne_zero.mpr (mul_pos (normal_pos l) (exp_pos _)).ne' hz

theorem proportional (u : Model l)
    (hu : ∀ x v, fderiv ℝ u x v = -(dot v x : ℂ) * u x) :
    ∃ c : ℂ, u = c • vector l := by
  refine ⟨u 0 / normal l,?_⟩
  ext x
  change u x = u 0 / (normal l : ℂ) * vector l x
  rw [determined u hu x,vector_apply,Complex.ofReal_mul,← mul_assoc,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (normal_pos l).ne'),mul_comm]

end BMSZ.Analysis.Heisenberg
