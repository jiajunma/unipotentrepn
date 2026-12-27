import CombUnipotent.Analysis.HeisenbergChart
import CombUnipotent.Analysis.HeisenbergSign
import CombUnipotent.Classical.Weights

/-!
# Symmetric quadratic operators on the oscillator vacuum

The annihilation generators aᵢ and the opposite generators cⱼ in the
chosen Heisenberg normalization have commutator -4 δᵢⱼ. The resulting
symmetrically ordered operator on the compact Lie algebra acts by
minus one half of the trace on the annihilation polarization.
-/

noncomputable section
namespace BMSZ.Analysis.Heisenberg
open Real Vacuum Finset

variable {l : ℕ}

theorem created (j : Fin l) (x : Coord l) :
    creation (axis j) (vector l) x =
      (-2 * (√2 : ℂ)) * (x j : ℂ) * vector l x := by
  rw [creation_apply, vector_derivative, axis_dot]
  ring

theorem created_deriv (i j : Fin l) (x : Coord l) :
    fderiv ℝ (creation (axis j) (vector l)) x (axis i) =
      (-2 * (√2 : ℂ)) * (axis i j : ℂ) * vector l x -
        (x i : ℂ) * creation (axis j) (vector l) x := by
  have hx : HasDerivAt (fun t : ℝ ↦ ((x + t • axis i) j : ℂ)) (axis i j : ℂ) 0 := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
      (((hasDerivAt_id' (0:ℝ)).mul_const (axis i j)).const_add (x j)).ofReal_comp
  have h := (hx.const_mul (-2 * (√2 : ℂ))).mul (along (vector l) x (axis i) 0)
  have hd := along (creation (axis j) (vector l)) x (axis i) 0
  simp_rw [created] at hd
  have he := hd.unique h
  simp only [zero_smul, add_zero, vector_derivative, axis_dot] at he
  rw [he, created]
  ring

theorem kill_created (i j : Fin l) :
    annihilator (axis i) (creation (axis j) (vector l)) =
      (if i = j then (-4 : ℂ) else 0) • vector l := by
  ext x
  rw [annihilator_apply, created_deriv, axis_dot]
  change _ = (if i = j then (-4 : ℂ) else 0) * vector l x
  rw [sub_add_cancel]
  have hs : (√2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  by_cases h : i = j
  · subst i
    simp only [axis, Pi.single_eq_same, Complex.ofReal_one, ite_true]
    linear_combination -2 * vector l x * hs
  · simp [axis, h, Ne.symm h]

/-- Symmetric ordering in the frame eᵢ - i fᵢ. The prefactor uses the
group law with the full symplectic form in the center. -/
def weyl (M : Matrix (Fin l) (Fin l) ℂ) (u : Model l) : Model l :=
  ∑ i, ∑ j, (M i j / 8) •
    (annihilator (axis i) (creation (axis j) u) +
      creation (axis j) (annihilator (axis i) u))

theorem weyl_vacuum (M : Matrix (Fin l) (Fin l) ℂ) :
    weyl M (vector l) = (-M.trace / 2) • vector l := by
  have h (i j : Fin l) :
      (M i j / 8) • (annihilator (axis i) (creation (axis j) (vector l)) +
        creation (axis j) (annihilator (axis i) (vector l))) =
      (if j = i then -M i i / 2 else 0) • vector l := by
    rw [vacuum_killed, map_zero, add_zero, kill_created, smul_smul]
    congr 1
    by_cases he : i = j
    · subst i
      simp only [ite_true]
      ring
    · simp [he, Ne.symm he]
  simp only [weyl, h, ← sum_smul, sum_ite_eq', mem_univ, ite_true,
    ← sum_div, sum_neg_distrib, Matrix.trace, Matrix.diag_apply]

theorem weyl_trace {X : Type*} [AddCommGroup X] [Module ℂ X]
    (b : Module.Basis (Fin l) ℂ X) (F : Module.End ℂ X) :
    weyl (LinearMap.toMatrix b b F) (vector l) =
      (-LinearMap.trace ℂ X F / 2) • vector l := by
  rw [weyl_vacuum, LinearMap.trace_eq_matrix_trace ℂ b]

end BMSZ.Analysis.Heisenberg
