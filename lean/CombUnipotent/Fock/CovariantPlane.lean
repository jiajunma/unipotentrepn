import CombUnipotent.Fock.CovariantCommon

/-! # The common Hermitian plane and its complexified infinitesimal action -/

noncomputable section

namespace BMSZ.UnitaryFock.Covariant
open Module LinearMap

open scoped ComplexConjugate

abbrev Plane := ℂ × ℂ

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def act (X : Mat) (v : Plane) : Plane :=
  (X 0 0 * v.1 + X 0 1 * v.2, X 1 0 * v.1 + X 1 1 * v.2)

def bar (v : Plane) : Plane := (conj v.1,conj v.2)

def pair (v u : Plane) : ℂ := v.1 * u.1 - v.2 * u.2

/-- Signature (1,1), linear in the first argument. -/
def form (v w : Plane) : ℂ := pair v (bar w)

def dual (X : Mat) : Mat := !![-X 0 0, X 1 0; X 0 1, -X 1 1]

def IsReal (X : Mat) : Prop := ∀ v w, form (act X v) w + form v (act X w) = 0

theorem dual_pair (X : Mat) (v u : Plane) :
    pair (act X v) u + pair v (act (dual X) u) = 0 := by
  simp [act,dual,pair]
  ring

theorem real_iff (X : Mat) : IsReal X ↔ ∀ w, bar (act X w) = act (dual X) (bar w) := by
  constructor
  · intro h w
    have ha (v : Plane) : pair v (bar (act X w)) = pair v (act (dual X) (bar w)) :=
      add_left_cancel ((h v w).trans (dual_pair X v (bar w)).symm)
    exact Prod.ext (by simpa [pair] using ha (1,0)) (by simpa [pair] using ha (0,1))
  · intro h v w
    unfold form
    rw [h,dual_pair]

/-- The second infinitesimal rotation has the opposite orientation. -/
def diagonal (e : Bool) : Mat := if e then !![0,0;0,-1] else !![1,0;0,0]

def boost (z : ℂ) : Mat := !![0,z;conj z,0]

def low : Mat := !![0,0;1,0]

theorem real_rotation (e : Bool) : IsReal (Complex.I • diagonal e) := by
  rw [real_iff]
  intro w
  cases e <;> simp [diagonal,dual,bar,act]

theorem real_boost (z : ℂ) : IsReal (boost z) := by
  rw [real_iff]
  intro w
  simp [boost,dual,bar,act]

theorem low_span : low = (1 / 2 : ℂ) • (boost 1 + Complex.I • boost Complex.I) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [low,boost,Complex.I_mul_I]

theorem low_bracket : low * diagonal false - diagonal false * low = low := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [low,diagonal]

theorem act_linear (X Y : Mat) (c : ℂ) (v w : Plane) :
    act (X + c • Y) v = act X v + c • act Y v ∧ act X (v + c • w) = act X v + c • act X w := by
  constructor <;> ext <;> simp [act] <;> ring

theorem dual_linear (X Y : Mat) (c : ℂ) : dual (X + c • Y) = dual X + c • dual Y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dual] <;> ring

theorem act_bracket (X Y : Mat) (v : Plane) :
    act (X * Y - Y * X) v = act X (act Y v) - act Y (act X v) := by
  ext <;> simp [act,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem dual_bracket (X Y : Mat) :
    dual (X * Y - Y * X) = dual X * dual Y - dual Y * dual X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dual,Matrix.mul_apply,Fin.sum_univ_two] <;> ring


theorem act_add (X Y : Mat) (v w : Plane) :
    act (X + Y) v = act X v + act Y v ∧ act X (v + w) = act X v + act X w := by
  simpa using act_linear X Y 1 v w

theorem act_smul (X : Mat) (c : ℂ) (v : Plane) :
    act (c • X) v = c • act X v ∧ act X (c • v) = c • act X v := by
  constructor <;> ext <;> simp [act] <;> ring

theorem dual_add (X Y : Mat) : dual (X + Y) = dual X + dual Y := by
  simpa using dual_linear X Y 1

theorem dual_smul (X : Mat) (c : ℂ) : dual (c • X) = c • dual X := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dual]

end BMSZ.UnitaryFock.Covariant
