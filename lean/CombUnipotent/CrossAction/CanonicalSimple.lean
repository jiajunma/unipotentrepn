import CombUnipotent.CrossAction.CanonicalRows

/-! # The ordinary Lusztig–Vogan rank one formulas in normalized coordinates -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open Table
open LaurentPolynomial (invert T)

/-- The eight ordinary rank-one cases. The current label is implicit.
The arguments of an imaginary-I move are its cross action and its
Cayley transform. For real II they are the cross action and the
inverse Cayley transform. -/
inductive Simple (A : Type)
  | up (a : A)
  | down (a : A)
  | imagI (a b : A)
  | realI (a b : A)
  | imagII (a b : A)
  | realII (a b : A)
  | compact
  | nonparity

namespace Simple

def v : Ring := T 1
def w : Ring := T (-1)
def eigenvalue : Ring := v + w

theorem vw : v * w = 1 := by
  rw [v,w,← LaurentPolynomial.T_add]
  exact LaurentPolynomial.T_zero

@[simp] theorem invert_v : invert v = w := by simp [v,w]

@[simp] theorem invert_w : invert w = v := by simp [v,w]

@[simp] theorem invert_eigenvalue : invert eigenvalue = eigenvalue := by
  simp [eigenvalue,add_comm]

variable {A B : Type}

/-- Standard column of $v^{-1}(T_s+1)$ in the normalized basis
$e_i=v^{-\ell(i)}L_i$ for the ordinary table of §7.5 of
Lusztig and Vogan. -/
def column (i : A) : Simple A → A → Ring
  | up a => w • seed i + seed a
  | down a => v • seed i + seed a
  | imagI a b => w • (seed i + seed a) + seed b
  | realI a b => (v-w) • seed i + (1-w^2) • (seed a + seed b)
  | imagII a b => (w+w) • seed i + (seed a + seed b)
  | realII a b => v • seed i - w • seed a + (1-w^2) • seed b
  | compact => eigenvalue • seed i
  | nonparity => 0

def map (f : A → B) : Simple A → Simple B
  | up a => up (f a)
  | down a => down (f a)
  | imagI a b => imagI (f a) (f b)
  | realI a b => realI (f a) (f b)
  | imagII a b => imagII (f a) (f b)
  | realII a b => realII (f a) (f b)
  | compact => compact
  | nonparity => nonparity

theorem mapped (f : A ↪ B) (i : A) (r : Simple A) :
    place f (column i r) = column (f i) (map f r) := by
  have hz : place f 0 = 0 := place_ext f _ _ (fun _ ↦ rfl) (fun _ _ ↦ rfl)
  have hn (x y : A → Ring) : place f (x-y) = place f x - place f y :=
    place_ext _ _ _ (by simp) (fun j hj ↦ by simp [off _ _ hj])
  cases r <;> simp only [map,column,place_add,place_smul,place_seed,hn,hz]

end Simple

end Canonical

end BMSZ.Counting.CrossAction
