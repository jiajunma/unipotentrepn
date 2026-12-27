import CombUnipotent.Analysis.CompactVacuumTensor
import CombUnipotent.Analysis.HeisenbergSign

/-! # Infinitesimal Weyl quantization on the actual Schwartz vacuum -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.Two.Fock

open Heisenberg Real Finset

variable {l : ℕ}


theorem creation_vector (i : Fin l) :
    ⇑(creation (axis i) (Vacuum.vector l)) =
      fun x ↦ (-2 * (√2 : ℂ)) * ((x i:ℂ) * Vacuum.vector l x) := by
  funext x
  rw [creation_apply,(killed_iff _ _).mp (vacuum_killed _),axis_dot]
  ring

theorem creation_derivative (i j : Fin l) (x : Coord l) :
    fderiv ℝ (creation (axis j) (Vacuum.vector l)) x (axis i) =
      (-2 * (√2:ℂ)) * ((x j : ℂ) * (- (x i:ℂ) * Vacuum.vector l x) +
        Vacuum.vector l x * ((axis i j : ℝ):ℂ)) := by
  let L := Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin l ↦ ℝ) j)
  have h := L.differentiableAt (x:=x)
  have hv := (Vacuum.vector l).differentiable x
  rw [creation_vector]
  change fderiv ℝ (fun y ↦ (-2 * (√2:ℂ)) * (L y * Vacuum.vector l y)) x (axis i) = _
  rw [fderiv_const_mul (h.fun_mul hv),fderiv_fun_mul h hv,ContinuousLinearMap.fderiv,
    smul_apply,add_apply,smul_apply,
    smul_apply,(killed_iff _ _).mp (vacuum_killed _),axis_dot]
  rfl

theorem annihilate_create (i j : Fin l) :
    annihilator (axis i) (creation (axis j) (Vacuum.vector l)) =
      (if i = j then (-4:ℂ) else 0) • Vacuum.vector l := by
  ext x
  rw [annihilator_apply,creation_derivative,axis_dot,creation_vector,smul_apply,
    smul_eq_mul]
  have h₂ : (√2:ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  by_cases h : i = j
  · subst j
    simp only [axis,Pi.single_eq_same,ite_true,Complex.ofReal_one]
    linear_combination (-2*Vacuum.vector l x) * h₂
  simp only [axis,Pi.single_eq_of_ne (Ne.symm h),ite_eq_right h,Complex.ofReal_zero]
  ring

/-- The infinitesimal compact action in symmetric ordering. The matrix
acts on the annihilation coordinates for the inverse transformation. -/
def weyl (A : Matrix (Fin l) (Fin l) ℂ) (u : Model l) : Model l :=
  ∑ i, ∑ j, (-A i j / 8) •
    (annihilator (axis i) (creation (axis j) u) +
     creation (axis j) (annihilator (axis i) u))

theorem weyl_vacuum (A : Matrix (Fin l) (Fin l) ℂ) :
    weyl A (Vacuum.vector l) = (A.trace / 2) • Vacuum.vector l := by
  unfold weyl
  rw [Matrix.trace,Finset.sum_div,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem i (mem_univ i)]
  · rw [annihilate_create,vacuum_killed,map_zero,add_zero,ite_eq_left rfl,smul_smul]
    congr 1
    rw [Matrix.diag_apply]
    ring
  intro j _ h
  rw [annihilate_create,vacuum_killed,map_zero,add_zero,ite_eq_right h.symm,zero_smul,smul_zero]

end BMSZ.Analysis.Symplectic.Two.Fock
