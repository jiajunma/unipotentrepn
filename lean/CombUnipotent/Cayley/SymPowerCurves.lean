import CombUnipotent.Cayley.SymPowerDifferential

/-! # Polynomial SL₂ curves realizing every tangent vector -/

noncomputable section

namespace BMSZ.Cayley.St.Binary
open Module LinearMap Module.End Complex MvPolynomial
open scoped Classical ComplexConjugate

variable {n : ℕ}

variable {g h : ℂ → Mat} {A B : Mat}

theorem Tangent.mul (u : Tangent g A) (v : Tangent h B) :
    Tangent (fun t ↦ g t * h t) (A+B) where
  start := by rw [u.start,v.start,one_mul]
  velocity i j := by
    have he : A+B = A*h 0 + g 0*B := by rw [u.start,v.start,mul_one,one_mul]
    rw [he]
    simp only [Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
    apply HasDerivAt.fun_sum
    intro k _
    exact (u.velocity i k).mul (v.velocity k j)

theorem Tangent.trace (u : Tangent g A) (h : ∀ t, (g t).det = 1) :
    A.trace = 0 := by
  have hd := ((u.velocity 0 0).mul (u.velocity 1 1)).sub
    ((u.velocity 0 1).mul (u.velocity 1 0))
  have hc : (fun t ↦ (g t).det) = fun _ ↦ (1:ℂ) := funext h
  simp only [Pi.mul_def,Pi.sub_def,← Matrix.det_fin_two,hc,u.start,Matrix.one_apply,
    Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,↓reduceIte,mul_one,one_mul,mul_zero,zero_mul,
    add_zero,sub_zero] at hd
  rw [Matrix.trace_fin_two]
  exact hd.unique (hasDerivAt_const _ _)

theorem tangent_line (A : Mat) : Tangent (fun t ↦ 1 + t • A) A where
  start := by simp
  velocity i j := by
    simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_mul] using
      (((hasDerivAt_id' (0:ℂ)).mul_const (A i j)).const_add ((1:Mat) i j))

theorem sl_line (m : Sl) (h : m.val.det = 0) :
    ∃ γ : ℂ → SLTwo, Tangent (fun t ↦ (γ t).val) m.val := by
  have he (t : ℂ) : (1 + t • m.val).det = 1 := by
    rw [Matrix.det_fin_two,Sl.diag] at h
    simp only [Matrix.det_fin_two,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.one_apply,Fin.zero_ne_one,Ne.symm Fin.zero_ne_one,↓reduceIte,Sl.diag]
    linear_combination t^2 * h
  exact ⟨fun t ↦ ⟨1+t • m.val,he t⟩,tangent_line _⟩

/-- A tangent direction is the sum of three traceless square-zero directions.
Multiplying their three affine lines realizes it inside SL₂ on the whole complex plane. -/
theorem sl_curve (m : Sl) :
    ∃ γ : ℂ → SLTwo, Tangent (fun t ↦ (γ t).val) m.val := by
  let a := m.val 0 0
  let b := m.val 0 1
  let c := m.val 1 0
  obtain ⟨u,hu⟩ := sl_line (Sl.mat a a (-a)) (by simp [Sl.mat,Matrix.det_fin_two])
  obtain ⟨v,hv⟩ := sl_line (Sl.mat 0 (b-a) 0) (by simp [Sl.mat,Matrix.det_fin_two])
  obtain ⟨w,hw⟩ := sl_line (Sl.mat 0 0 (c+a)) (by simp [Sl.mat,Matrix.det_fin_two])
  have h : (Sl.mat a a (-a)).val + (Sl.mat 0 (b-a) 0).val + (Sl.mat 0 0 (c+a)).val = m.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Sl.mat,a,b,c,Sl.diag]
  refine ⟨fun t ↦ u t * v t * w t,?_⟩
  rw [← h]
  exact (hu.mul hv).mul hw

theorem sl_tangent_iff (A : Mat) :
    (∃ γ : ℂ → SLTwo, Tangent (fun t ↦ (γ t).val) A) ↔ A.trace = 0 := by
  constructor
  · rintro ⟨γ,hγ⟩
    exact hγ.trace (fun t ↦ (γ t).prop)
  · intro h
    exact sl_curve ⟨A,h⟩

end BMSZ.Cayley.St.Binary
