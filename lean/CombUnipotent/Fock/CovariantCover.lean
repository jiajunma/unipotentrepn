import CombUnipotent.Fock.CovariantPlane

/-! # The common determinant cover of U(1,1) -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

open scoped ComplexConjugate

theorem act_one (v : Plane) : act 1 v = v := by
  simp [act]

theorem act_mul (g h : Mat) (v : Plane) : act (g * h) v = act g (act h v) := by
  ext <;> simp [act,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

def Preserves (g : Mat) : Prop := ∀ v w, form (act g v) (act g w) = form v w

/-- The determinant cover of U(1,1) of Table 2.1 in the common group
of the three-box test. -/
def cover : Subgroup (Matˣ × ℂˣ) where
  carrier := {p | Preserves p.1.val ∧ p.2.val ^ 2 = p.1.val.det}
  one_mem' := by
    constructor
    · intro v w
      simp [act_one]
    · simp
  mul_mem' := by
    intro x y hx hy
    constructor
    · intro v w
      simp only [Prod.fst_mul,Units.val_mul,act_mul]
      rw [hx.1,hy.1]
    · simp only [Prod.fst_mul,Prod.snd_mul,Units.val_mul,mul_pow,hx.2,hy.2,Matrix.det_mul]
  inv_mem' := by
    intro x hx
    constructor
    · intro v w
      rw [← hx.1 (act (x⁻¹).1.val v) (act (x⁻¹).1.val w)]
      simp only [Prod.fst_inv,← act_mul,Units.mul_inv,act_one]
    · apply mul_left_cancel₀ (pow_ne_zero 2 x.2.ne_zero)
      trans (1 : ℂ)
      · rw [← mul_pow,Prod.snd_inv,Units.mul_inv,one_pow]
      · rw [hx.2,← Matrix.det_mul,Prod.fst_inv,Units.mul_inv,Matrix.det_one]

def matrix : cover →* Mat :=
  (Units.coeHom _).comp ((MonoidHom.fst _ _).comp cover.subtype)

def phase : cover →* ℂ :=
  (Units.coeHom _).comp ((MonoidHom.snd _ _).comp cover.subtype)

theorem phase_squared (g : cover) : phase g ^ 2 = (matrix g).det := g.property.2

theorem matrix_preserves (g : cover) : Preserves (matrix g) := g.property.1

theorem phase_ne_zero (g : cover) : phase g ≠ 0 := g.val.2.ne_zero

theorem cover_ext {g h : cover} (hm : matrix g = matrix h) (hp : phase g = phase h) : g = h :=
  Subtype.ext (Prod.ext (Units.ext hm) (Units.ext hp))

def sheet (g : Mat) (z : ℂ) (hg : Preserves g) (hz : z ≠ 0) (hs : z ^ 2 = g.det) : cover :=
  ⟨(Matrix.GeneralLinearGroup.mkOfDetNeZero g (hs ▸ pow_ne_zero 2 hz),Units.mk0 z hz),hg,hs⟩

theorem matrix_sheet (g : Mat) (z : ℂ) (hg : Preserves g) (hz : z ≠ 0) (hs : z ^ 2 = g.det) :
    matrix (sheet g z hg hz hs) = g := rfl

theorem phase_sheet (g : Mat) (z : ℂ) (hg : Preserves g) (hz : z ≠ 0) (hs : z ^ 2 = g.det) :
    phase (sheet g z hg hz hs) = z := rfl

end BMSZ.UnitaryFock.Covariant
