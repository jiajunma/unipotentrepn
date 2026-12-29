import CombUnipotent.CrossAction.CanonicalClosed
import CombUnipotent.CrossAction.CanonicalWall

/-! # Local separation for the ordinary Lusztig–Vogan comparison

The difficult row in §8.5 has a type I imaginary ascent and a cross mate
of exactly the same length. At eigenvalue v + v⁻¹ the two coordinates
agree. At eigenvalue zero a second simple root separates the mate.
-/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical
open Table
open LaurentPolynomial (invert)

namespace Simple
variable {A B I J : Type}

/-- Length and distinctness data, local to one integral root. -/
def Ranked (d : A → ℕ) (i : A) : Simple A → Prop
  | up a => d i < d a
  | down a => d a < d i
  | imagI a b => a ≠ i ∧ d a = d i ∧ d i < d b
  | realI a b => d a < d i ∧ d b < d i
  | imagII a b => d i < d a ∧ d i < d b
  | realII a b => d a = d i ∧ d b < d i
  | compact | nonparity => True

variable {R : I → A → Simple A} {s : I} {d : A → ℕ} {j a b : A}

/-- The two type I imaginary parameters have identical rows in the
normalized generator, even though the columns are indexed separately. -/
theorem imagI_rows (recip : ∀ i, Reciprocal (R s) i)
    (r : Ranked d j (R s j)) (p : R s j = .imagI a b) (i : A) :
    matrix R s i j = matrix R s i a := by
  have h := recip j
  unfold Reciprocal at h
  rw [p] at h r
  change R s a = .imagI j b ∧ (R s b = .realI j a ∨ R s b = .realI a j) at h
  change a ≠ j ∧ d a = d j ∧ d j < d b at r
  have hj := r.1
  have hb : b ≠ j := fun e ↦ r.2.2.ne (congrArg d e.symm)
  have ha : b ≠ a := fun e ↦ r.2.2.ne ((congrArg d e).trans r.2.1).symm
  by_cases u : i = j
  · subst i
    simp [matrix,p,column,seed,hj,hj.symm,hb,ha]
  by_cases v : i = a
  · subst i
    simp [matrix,h.1,column,seed,hj,hj.symm,hb,ha]
  by_cases w : i = b
  · subst i
    rcases h.2 with e | e <;> simp [matrix,e,column,seed,hj,hj.symm,hb,ha]
  have zero : matrix R s i j = 0 := by
    by_contra nz
    have k := row recip nz u
    rw [p] at k
    exact Or.elim k v w
  rw [zero]
  symm
  by_contra nz
  have k := row recip nz v
  rw [h.1] at k
  exact Or.elim k u w

variable [Fintype A] {x : A → Ring}

theorem imagI_equal (recip : ∀ i, Reciprocal (R s) i)
    (r : Ranked d j (R s j)) (p : R s j = .imagI a b)
    (e : act (matrix R s) x = eigenvalue • x) : x j = x a := by
  apply mul_left_cancel₀ value_ne_zero
  change (eigenvalue • x) j = (eigenvalue • x) a
  rw [← e]
  exact sum_congr rfl fun i _ ↦ by rw [imagI_rows recip r p i]

/-- Eliminate both equal-length coordinates, using only the vanishing
of the unique higher Cayley transform. -/
theorem imagI_clear (recip : ∀ i, Reciprocal (R s) i)
    (r : Ranked d j (R s j)) (p : R s j = .imagI a b)
    (e : act (matrix R s) x = eigenvalue • x) (high : x b = 0) : x j = 0 := by
  have eq := imagI_equal recip r p e
  have h := recip j
  unfold Reciprocal at h
  rw [p] at h r
  change R s a = .imagI j b ∧ (R s b = .realI j a ∨ R s b = .realI a j) at h
  change a ≠ j ∧ d a = d j ∧ d j < d b at r
  have hb : b ≠ j := fun f ↦ r.2.2.ne (congrArg d f.symm)
  have z : act (matrix R s) x j = (w + w) * x j := by
    rw [act,← sum_subset (subset_univ ({j,a} : Finset A))]
    · rw [sum_pair r.1.symm]
      simp [matrix,p,h.1,column,seed,r.1,hb,← eq,mul_comm,mul_add]
    intro i _ hi
    simp only [mem_insert,mem_singleton,not_or] at hi
    by_cases nz : matrix R s i j = 0
    · exact mul_eq_zero_of_right _ nz
    have k := row recip nz hi.1
    rw [p] at k
    change i = a ∨ i = b at k
    rw [k.resolve_left hi.2,high,zero_mul]
  rw [e,Pi.smul_apply,smul_eq_mul] at z
  exact (mul_eq_zero.mp (show (w + w - eigenvalue) * x j = 0 by
    rw [sub_mul,z,sub_self])).resolve_left (sub_ne_zero.mpr twice_ne_value)

end Simple
end Canonical
end BMSZ.Counting.CrossAction
