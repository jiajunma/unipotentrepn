import CombUnipotent.Cartans.RealMatrixSOOrbits

/-! # General paired weight data for symplectic and quaternionic spaces -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

/-- In a normalized weight basis let K = JL. Its coefficient on
each line is a real sign. The coefficient of J can have phase i. -/
structure Data (I : Type) where
  ε : ℂ
  d : ℂ
  ε_sq : ε * ε = 1
  d_sq : d * d = 1
  pair : Perm I
  bar : Perm I
  pair_sq : ∀ i, pair (pair i) = i
  bar_sq : ∀ i, bar (bar i) = i
  commute : ∀ i, bar (pair i) = pair (bar i)
  k : I → ℂ
  j : I → ℂ
  k_sq : ∀ i, k i * k i = 1
  k_pair : ∀ i, k (pair i) = ε * k i
  j_unit : ∀ i, j i * conj (j i) = 1
  j_bar : ∀ i, j (bar i) = ε*d*j i
  jk : ∀ i, k i * j (pair i) = conj (j i) * k (bar i)

namespace Data
variable (D : Data I)

theorem ε_conj : conj D.ε = D.ε := by
  rcases mul_self_eq_one_iff.mp D.ε_sq with h|h <;> simp [h]

theorem d_conj : conj D.d = D.d := by
  rcases mul_self_eq_one_iff.mp D.d_sq with h|h <;> simp [h]

theorem k_conj (i : I) : conj (D.k i) = D.k i := by
  rcases mul_self_eq_one_iff.mp (D.k_sq i) with h|h <;> simp [h]

theorem sign_sq : (D.ε*D.d) * (D.ε*D.d) = 1 := by
  rw [mul_mul_mul_comm,D.ε_sq,D.d_sq,one_mul]

theorem j_product (i : I) : D.k (D.bar i) * D.j i * D.j (D.pair i) = D.k i := by
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (D.k_sq i))
  calc
    _ = (D.j i * D.k (D.bar i)) * (D.k i * D.j (D.pair i)) := by ring
    _ = _ := by rw [D.jk,mul_mul_mul_comm,D.j_unit,D.k_sq,D.k_sq,one_mul]

def conjugation (p : Perm I) (c : I → ℂ) : Vec I →ₗ⋆[ℂ] Vec I where
  toFun x i := c (p i) * conj (x (p i))
  map_add' x y := by ext i : 1; simp [mul_add]
  map_smul' z x := by ext i : 1; simp [mul_left_comm]

def J := conjugation D.bar D.j
def K := conjugation D.pair D.k

theorem J_bar (x : Vec I) (i : I) :
    D.J x (D.bar i) = D.j i * conj (x i) := by
  change D.j (D.bar (D.bar i)) * conj (x (D.bar (D.bar i))) = _
  rw [D.bar_sq]

theorem K_pair (x : Vec I) (i : I) :
    D.K x (D.pair i) = D.k i * conj (x i) := by
  change D.k (D.pair (D.pair i)) * conj (x (D.pair (D.pair i))) = _
  rw [D.pair_sq]

theorem J_sq (x : Vec I) : D.J (D.J x) = (D.ε*D.d) • x := by
  funext i
  change D.j (D.bar i) * conj (D.J x (D.bar i)) = D.ε * D.d * x i
  rw [J_bar,D.j_bar,map_mul,Complex.conj_conj,← mul_assoc, mul_assoc _ (D.j i),D.j_unit,mul_one]

theorem K_sq (x : Vec I) : D.K (D.K x) = D.ε • x := by
  funext i
  change D.k (D.pair i) * conj (D.K x (D.pair i)) = D.ε * x i
  rw [K_pair,D.k_pair,map_mul,Complex.conj_conj,D.k_conj,← mul_assoc,
    mul_assoc D.ε (D.k i) (D.k i),D.k_sq,mul_one]

theorem JK (x : Vec I) : D.J (D.K x) = D.K (D.J x) := by
  funext i
  obtain ⟨r,rfl⟩ := D.bar.surjective i
  obtain ⟨s,rfl⟩ := D.pair.surjective r
  rw [J_bar,K_pair,D.commute,K_pair,J_bar,map_mul,map_mul,D.k_conj,← mul_assoc,← mul_assoc,
    mul_comm _ (D.k s),D.jk,mul_comm (D.k (D.bar s))]
end Data

end BMSZ.Counting.RealMatrix.Standard
