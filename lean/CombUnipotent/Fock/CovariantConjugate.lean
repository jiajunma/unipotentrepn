import CombUnipotent.Fock.CovariantCircle

/-! # Conjugation is a different second-factor action on the common cover -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

open scoped ComplexConjugate

def conjugate (g : Mat) : Mat := g.map (starRingEnd ℂ)

theorem conjugate_mul (g h : Mat) :
    conjugate (g * h) = conjugate g * conjugate h := Matrix.map_mul

theorem conjugate_twice (g : Mat) : conjugate (conjugate g) = g := by
  ext i j
  simp [conjugate]

theorem conjugate_act (g : Mat) (v : Plane) : act (conjugate g) v = bar (act g (bar v)) := by
  simp [act,bar,conjugate]

theorem form_bar (v w : Plane) : form (bar v) (bar w) = conj (form v w) := by
  simp [form,pair,bar]

theorem conjugate_preserves {g : Mat} (hg : Preserves g) : Preserves (conjugate g) := by
  intro v w
  rw [conjugate_act,conjugate_act,form_bar,hg,form_bar,starRingEnd_self_apply]

theorem conjugate_det (g : Mat) : (conjugate g).det = conj g.det := by
  simp [conjugate,Matrix.det_fin_two]

def conjugateSheet (g : cover) : cover :=
  sheet (conjugate (matrix g)) (conj (phase g)) (conjugate_preserves (matrix_preserves g))
    (by simp [phase_ne_zero]) (by rw [conjugate_det,← phase_squared,map_pow])

theorem matrix_conjugate (g : cover) : matrix (conjugateSheet g) = conjugate (matrix g) := rfl

theorem phase_conjugate (g : cover) : phase (conjugateSheet g) = conj (phase g) := rfl

theorem sheet_twice (g : cover) : conjugateSheet (conjugateSheet g) = g := by
  apply cover_ext
  · rw [matrix_conjugate,matrix_conjugate,conjugate_twice]
  · rw [phase_conjugate,phase_conjugate,starRingEnd_self_apply]

/-- The alternative second-factor convention on the actual cover. -/
def opposition : cover ≃* cover where
  toFun := conjugateSheet
  invFun := conjugateSheet
  left_inv := sheet_twice
  right_inv := sheet_twice
  map_mul' := by
    intro g h
    apply cover_ext
    · rw [matrix_conjugate,map_mul,conjugate_mul,map_mul,matrix_conjugate,matrix_conjugate]
    · rw [phase_conjugate,map_mul,map_mul,map_mul,phase_conjugate,phase_conjugate]

theorem opposite_act (g : cover) (v : Plane) :
    act (matrix (opposition g)) v = bar (act (matrix g) (bar v)) :=
  conjugate_act _ _

theorem opposition_deck {g : cover} (hg : matrix g = 1) : opposition g = g := by
  apply cover_ext
  · change conjugate (matrix g) = _
    rw [hg]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · change conj (phase g) = phase g
    have h := phase_squared g
    rw [hg,Matrix.det_one,sq_eq_one_iff] at h
    rcases h with h|h <;> simp [h]

def imaginaryScalar : cover := sheet !![Complex.I,0;0,Complex.I] Complex.I
  (by apply preserves_of_columns <;> simp) Complex.I_ne_zero
  (by simp [Matrix.det_fin_two,Complex.I_sq])

/-- Even after forgetting the phase of the cover the two embeddings
are distinct. They act by i and by −i on the first basis vector. -/
theorem opposite_distinct :
    act (matrix imaginaryScalar) (1,0) ≠ act (matrix (opposition imaginaryScalar)) (1,0) := by
  rw [opposite_act]
  intro h
  have hd := congrArg (fun z : Plane ↦ z.1.im) h
  norm_num [imaginaryScalar,matrix_sheet,act,bar] at hd

end BMSZ.UnitaryFock.Covariant
