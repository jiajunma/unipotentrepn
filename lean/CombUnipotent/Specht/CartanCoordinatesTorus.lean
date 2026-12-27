import CombUnipotent.Specht.CartanCoordinatesConjugation

/-!
# The real diagonal group separates the paired weight lines

The columns of a real Cartan are tested with diagonal isometries satisfying
the real structure. No hypothesis on the support of the normalizing matrix
is needed. Even when a line is mapped by conjugation to its partner or to
itself, the test separates that line from every other one.
-/

noncomputable section
namespace BMSZ.Counting.Wreath.TypeD.Lines
open Equiv Finset SignedPerm Paired Complex
open scoped Classical ComplexConjugate

variable {K : Type} {t s r : ℕ}

/-- The diagonal multipliers that commute with the real structure. -/
def Torus (z : LinesOf t s r K → ℂ) : Prop :=
  Reciprocal z ∧ ∀ x, z (bar t s r K x) = conj (z x)

private def a : ℂ := 1 + Complex.I
private def b : ℂ := (1 - Complex.I) / 2

private theorem inverse_ab : a * b = 1 := by
  unfold a b
  rw [← mul_div_assoc,add_mul,one_mul,mul_sub,mul_one,Complex.I_mul_I]
  ring

private theorem separate_values {u v w : ℂ}
    (hu : u = a ∨ u = b ∨ u = 1) (hv : v = b ∨ v = 1) (hw : w = a ∨ w = b ∨ w = 1) :
    a * conj u ≠ v * conj w := by
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with rfl|rfl|rfl <;>
    norm_num [a,b,Complex.ext_iff,Complex.div_re,Complex.div_im,Complex.normSq_apply]

variable [DecidableEq K]

private def test (x y : LinesOf t s r K) : ℂ :=
  if y = x then a else if y = Paired.swap _ x then b else 1

private theorem test_values (x y : LinesOf t s r K) :
    test x y = a ∨ test x y = b ∨ test x y = 1 := by
  unfold test
  split_ifs <;> simp

private theorem test_reciprocal (x : LinesOf t s r K) : Reciprocal (test x) := by
  intro y
  have h₂ (u : LinesOf t s r K) : Paired.swap _ (Paired.swap _ u) = u := by
    rcases u with ⟨i,v⟩
    simp
  have hn : Paired.swap _ x ≠ x := by
    rcases x with ⟨i,_|_⟩ <;> simp
  by_cases he : y = x
  · subst y
    simp [test,hn,inverse_ab]
  by_cases hf : y = Paired.swap _ x
  · subst y
    simp [test,hn,h₂,mul_comm b a,inverse_ab]
  have hh : Paired.swap _ y ≠ x := fun h ↦ hf ((h₂ y).symm.trans (congrArg (Paired.swap _) h))
  simp [test,he,hf,hh]

/-- Average multiplicatively over conjugation to make the test real. -/
def probe (x y : LinesOf t s r K) : ℂ :=
  test x y * conj (test x (bar t s r K y))

theorem probe_torus (x : LinesOf t s r K) : Torus (probe x) := by
  constructor
  · intro y
    have hc : PairedLines (bar t s r K) := onLines_paired _
    unfold probe
    rw [hc y,mul_mul_mul_comm,← map_mul,test_reciprocal x y,
      test_reciprocal x (bar t s r K y),map_one,one_mul]
  · intro y
    simp [probe,bar_sq,mul_comm]

theorem probe_separates {x y : LinesOf t s r K} (h : x ≠ y) : probe x x ≠ probe x y := by
  have ht : test x y = b ∨ test x y = 1 := by
    simp only [test,ite_eq_right h.symm]
    split <;> simp
  unfold probe
  rw [show test x x = a by simp [test]]
  exact separate_values (test_values _ _) ht (test_values _ _)

variable [Fintype K]

/-- Normalization written without choosing inverse matrices. -/
def Normalizes (A : Matrix (LinesOf t s r K) (LinesOf t s r K) ℂ) : Prop :=
  (∀ z, Torus z → ∃ w, Torus w ∧ A * Matrix.diagonal z = Matrix.diagonal w * A) ∧
  (∀ w, Torus w → ∃ z, Torus z ∧ A * Matrix.diagonal z = Matrix.diagonal w * A)

variable {A : Matrix (LinesOf t s r K) (LinesOf t s r K) ℂ}

theorem same_column (h : Normalizes A) {x i j : LinesOf t s r K}
    (hi : A x i ≠ 0) (hj : A x j ≠ 0) : i = j := by
  obtain ⟨w,_,he⟩ := h.1 _ (probe_torus i)
  have hw (y : LinesOf t s r K) (hy : A x y ≠ 0) : probe i y = w x := by
    have ha := congrArg (fun M : Matrix _ _ ℂ ↦ M x y) he
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (w x)] at ha
    exact mul_left_cancel₀ hy ha
  by_contra hn
  exact probe_separates hn ((hw i hi).trans (hw j hj).symm)

/-- The normalization condition itself forces a single support permutation. -/
theorem monomial (hd : A.det ≠ 0) (h : Normalizes A) :
    ∃ p z, A = matrix p z := by
  have hr (i : LinesOf t s r K) : ∃ j, A i j ≠ 0 := by
    by_contra! hz
    exact hd (Matrix.det_eq_zero_of_row_eq_zero i hz)
  choose q hq using hr
  have hs : Function.Surjective q := by
    intro j
    by_contra! hj
    apply hd
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    by_contra hi
    exact hj i (same_column h (hq i) hi)
  let p := Equiv.ofBijective q (Finite.surjective_iff_bijective.mp hs)
  refine ⟨p,fun i ↦ A i (q i),?_⟩
  ext i j
  rw [matrix_apply]
  split
  · next he => rw [← he]; rfl
  · next hn =>
    by_contra hij
    exact hn (same_column h (hq i) hij)

end BMSZ.Counting.Wreath.TypeD.Lines
