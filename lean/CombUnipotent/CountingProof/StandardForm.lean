import CombUnipotent.CountingProof.CompatibleMetric
import CombUnipotent.Orbit.FormClassification
import CombUnipotent.Orbit.StandardString

/-! # The bilinear forms and real structures of Counting §6.1

For the six classical labels the form, the conjugate-linear map and the two
signs suffice to produce a Cartan operator. Neither a chosen orientation nor
the dimension parity of an ambient group enters this construction. In
particular the class [B] also contains even-dimensional orthogonal spaces.
-/

noncomputable section

namespace BMSZ.Counting.Standard
open BMSZ.Orbit BMSZ.Analysis BMSZ.ClassicalSpace Module
open scoped ComplexConjugate

/-- The sign in the symmetry law for the complex bilinear form. -/
def symmetry (s : Kind) : ℂ := if orthogonal s then 1 else -1

/-- Sign in the J-transformation law of the associated Hermitian form. -/
def dot (s : Kind) : ℂ := if oddFree s then 1 else -1

theorem dot_cases (s : Kind) : dot s = 1 ∨ dot s = -1 := by
  unfold dot
  split <;> simp

theorem sign_product (s : Kind) : symmetry s * dot s = jsign (quaternionic s) := by
  cases s <;> norm_num [symmetry, dot, jsign, Orbit.orthogonal, oddFree, quaternionic]

/-- The data of (6.2)–(6.3), also allowing the alternating cases. -/
structure FormSpace (s : Kind) (V : Type*) [AddCommGroup V] [Module ℂ V] where
  B : LinearMap.BilinForm ℂ V
  J : V →ₗ⋆[ℂ] V
  regular : B.Nondegenerate
  swap : ∀ x y, B y x = symmetry s * B x y
  square : JSquare (quaternionic s) J
  real : ∀ x y, B (J x) (J y) = conj (B x y)

namespace FormSpace

variable {s : Kind} {V : Type*} [AddCommGroup V] [Module ℂ V] (A : FormSpace s V)

theorem phase_conj (s : Kind) : conj (phase (dot s)) = dot s * phase (dot s) := by
  rcases dot_cases s with h | h <;> norm_num [h, phase]

/-- This form uses the original J. No grading is needed to define its inertia. -/
def form : Hermitian V where
  B x y := phase (dot s) * A.B x (A.J y)
  add x y z := by simp [mul_add]
  smul c x y := by simp [mul_left_comm]
  herm x y := by
    rw [map_mul, phase_conj, ← A.real, A.square, LinearMap.BilinForm.smul_right,
      A.swap y (A.J x), ← sign_product s]
    have hs : symmetry s * symmetry s = 1 := by unfold symmetry; split <;> simp
    have hd : dot s * dot s = 1 := mul_self_eq_one_iff.mpr (dot_cases s)
    calc
      _ = symmetry s * symmetry s * (dot s * dot s) *
          (phase (dot s) * A.B y (A.J x)) := by ring
      _ = _ := by rw [hs, hd, mul_one, one_mul]

theorem nonsingular (x : V) (h : ∀ y, A.form.B x y = 0) : x = 0 := by
  apply A.regular.1
  intro y
  obtain ⟨z, rfl⟩ := A.square.surjective y
  have hp : phase (dot s) ≠ 0 := by unfold phase; split <;> simp
  exact (mul_eq_zero.mp (h z)).resolve_left hp

theorem form_J (x y : V) : A.form.B (A.J x) (A.J y) = dot s * conj (A.form.B x y) := by
  change phase (dot s) * A.B (A.J x) (A.J (A.J y)) =
    dot s * conj (phase (dot s) * A.B x (A.J y))
  rw [A.real, map_mul, phase_conj, ← mul_assoc, ← mul_assoc,
    mul_self_eq_one_iff.mpr (dot_cases s), one_mul]

variable [FiniteDimensional ℂ V]

def grading : Hermitian.Grading A.form A.J (dot s) :=
  Classical.choice (polar A.square A.nonsingular (dot_cases s) A.form_J)

/-- Extend the given structures on the same vector space. -/
def space : ClassicalSpace V where
  ε := symmetry s
  d := dot s
  ε_sq := by unfold symmetry; split <;> simp
  d_sq := mul_self_eq_one_iff.mpr (dot_cases s)
  B := A.B
  J := A.J
  L := A.grading.L
  B_swap := A.swap
  J_sq x := by rw [sign_product]; exact A.square x
  L_sq := A.grading.sq (dot_cases s)
  B_J := A.real
  B_L := A.grading.isometry_B (dot_cases s) A.square.surjective (fun _ _ ↦ rfl)
  comm := A.grading.commute (dot_cases s)
  pos := A.grading.positive_B (fun _ _ ↦ rfl)

theorem rowType : RowType A.space s 0 :=
  ⟨by rw [pow_zero, mul_one]; rfl, sign_product s⟩

theorem signature : A.space.gradingSignature = A.form.indices ⊤ := by
  have ext (Q R : Hermitian V) (he : Q.B = R.B) : Q = R := by
    cases Q
    cases R
    congr
  have eq : ((zero_real A.space).form 0) = A.form := by
    apply ext
    funext x y
    rw [RealElement.form_apply, primitive_zero]
    rfl
  rw [← (zero_real A.space).total_zero, RealElement.total, eq]

theorem allowed : RowOK s (A.form.indices ⊤) := by
  rw [← A.signature]
  exact A.rowType.allowed

theorem dimension : (A.form.indices ⊤).1 + (A.form.indices ⊤).2 = finrank ℂ V := by
  rw [← A.signature]
  exact A.space.gradingSignature_sum

end FormSpace

end BMSZ.Counting.Standard
