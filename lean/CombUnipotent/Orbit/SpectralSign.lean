import CombUnipotent.Orbit.HermitianOperator

/-! # The sign of a nonsingular self-adjoint operator -/

noncomputable section

namespace BMSZ.Orbit.SpectralSign
open Module LinearMap
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ V) (w : ι → ℝ)

def sign (r : ℝ) : ℂ := if 0 < r then 1 else -1

theorem sq (r : ℝ) : sign r * sign r = 1 := by unfold sign; split <;> simp

theorem real (r : ℝ) : conj (sign r) = sign r := by unfold sign; split <;> simp

theorem neg {r : ℝ} (h : r ≠ 0) : sign (-r) = -sign r := by
  rcases h.lt_or_gt with hr|hr <;> simp [sign,hr,not_lt.mpr hr.le]

theorem absolute (r : ℝ) : (r : ℂ) * sign r = (|r| : ℝ) := by
  rcases le_or_gt r 0 with hr|hr
  · simp [sign,not_lt.mpr hr,abs_of_nonpos hr]
  · simp [sign,hr,abs_of_pos hr]

def op : Module.End ℂ V := b.toBasis.constr ℂ (fun i ↦ sign (w i) • b i)

theorem basis (i : ι) : op b w (b i) = sign (w i) • b i := by
  unfold op
  exact b.toBasis.constr_basis ℂ _ i

theorem coordinate (x : V) (i : ι) : ⟪b i,op b w x⟫_ℂ = sign (w i) * ⟪b i,x⟫_ℂ := by
  classical
  rw [← b.sum_repr x,map_sum,inner_sum,inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,basis,inner_smul_right,inner_smul_right,inner_smul_right,
    orthonormal_iff_ite.mp b.orthonormal]
  by_cases h : i = j
  · subst j; ring
  · simp [h]

theorem determine {x y : V} (h : ∀ i, ⟪b i,x⟫_ℂ = ⟪b i,y⟫_ℂ) : x = y := by
  apply b.repr.injective
  ext i : 1
  rw [b.repr_apply_apply,b.repr_apply_apply,h]

theorem involutive (x : V) : op b w (op b w x) = x := by
  apply determine b
  intro i
  rw [coordinate,coordinate,← mul_assoc,sq,one_mul]

theorem unitary (x y : V) : ⟪op b w x,op b w y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [← b.sum_inner_mul_inner,← b.sum_inner_mul_inner x y]
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_conj_symm (op b w x),coordinate,coordinate,map_mul,real,
    inner_conj_symm,mul_mul_mul_comm,sq,one_mul]

variable {A : Module.End ℂ V} {J : V →ₗ⋆[ℂ] V} {d : ℂ}

/-- Record the eigenvalues on coordinates, which also determines
the action on every vector of a repeated eigenspace. -/
def Diagonal (A : Module.End ℂ V) : Prop :=
  ∀ x i, ⟪b i,A x⟫_ℂ = (w i : ℂ) * ⟪b i,x⟫_ℂ

theorem eigen (ha : Diagonal b w A) {x : V} {r : ℝ} (he : A x = (r : ℂ) • x) :
    op b w x = sign r • x := by
  apply determine b
  intro i
  rw [coordinate,inner_smul_right]
  have h := ha x i
  rw [he,inner_smul_right] at h
  by_cases hz : ⟪b i,x⟫_ℂ = 0
  · simp [hz]
  rw [Complex.ofReal_inj.mp (mul_right_cancel₀ hz h)]

theorem commute (ha : Diagonal b w A) (x : V) : A (op b w x) = op b w (A x) := by
  apply determine b
  intro i
  rw [ha,coordinate,coordinate,ha,mul_left_comm]

theorem positive (ha : Diagonal b w A) (hw : ∀ i, w i ≠ 0)
    {x : V} (hx : x ≠ 0) : 0 < (⟪x,A (op b w x)⟫_ℂ).re := by
  have ht (i : ι) :
      (⟪x,b i⟫_ℂ * ⟪b i,A (op b w x)⟫_ℂ).re = |w i| * Complex.normSq ⟪b i,x⟫_ℂ := by
    rw [ha,coordinate,← mul_assoc (w i : ℂ),absolute,← inner_conj_symm x,
      mul_comm (conj _),mul_assoc,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]
  rw [← b.sum_inner_mul_inner,Complex.re_sum]
  simp only [ht]
  apply Finset.sum_pos' (fun i _ ↦ mul_nonneg (abs_nonneg _) (Complex.normSq_nonneg _))
  have hm : ∃ i, ⟪b i,x⟫_ℂ ≠ 0 := by
    by_contra! h
    exact hx (determine b (fun i ↦ by rw [h,inner_zero_right]))
  obtain ⟨i,hi⟩ := hm
  exact ⟨i,Finset.mem_univ _,mul_pos (abs_pos.mpr (hw i)) (Complex.normSq_pos.mpr hi)⟩

theorem conjugation (ha : Diagonal b w A) (he : ∀ i, A (b i) = (w i : ℂ) • b i)
    (hw : ∀ i, w i ≠ 0) (hd : d = 1 ∨ d = -1) (hj : ∀ x, A (J x) = d • J (A x))
    (x : V) : op b w (J x) = d • J (op b w x) := by
  have hi (i : ι) : op b w (J (b i)) = d • J (op b w (b i)) := by
    have ha' := hj (b i)
    rw [he,map_smulₛₗ,Complex.conj_ofReal,smul_smul] at ha'
    rw [basis,map_smulₛₗ,real]
    rcases hd with rfl|rfl
    · rw [one_mul] at ha'
      rw [one_smul,eigen b w ha ha']
    · rw [neg_one_mul,← Complex.ofReal_neg] at ha'
      rw [eigen b w ha ha',neg (hw i),neg_smul,neg_one_smul]
  rw [← b.sum_repr x,map_sum,map_sum,map_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smulₛₗ,map_smul,hi,map_smul,map_smulₛₗ,smul_comm d]

end BMSZ.Orbit.SpectralSign
