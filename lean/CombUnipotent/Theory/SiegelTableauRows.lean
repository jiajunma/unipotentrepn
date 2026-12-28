import CombUnipotent.Theory.SiegelDominancePartition

/-! # Finite row choices for a product of flag minors -/

noncomputable section

namespace BMSZ.Theory.SiegelTableau
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff
open SiegelInfinitesimal
open SiegelPropagation
open SiegelLadder
open SiegelColumns SiegelMinor

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

variable {s : Bool} {V : Submodule ℂ (H Q → ℂ)}
  {i j : Fin m} {μ : Fin m → ℂ}
variable {k : Fin m}
variable {x : Fin n → ℕ} {r N : ℕ}

abbrev Pattern (m N : ℕ) (x : Fin n → ℕ) := (j : Fin N) → Fin (height x j.val) → Fin m

def read (N : ℕ) (x : Fin n → ℕ) (T : Rows m) : Pattern m N x :=
  fun j i ↦ T j.val i.val

def rows (hm : 0 < m) (T : Pattern m N x) : Rows m :=
  fun j i ↦ if hj : j < N then
    if hi : i < height x j then T ⟨j,hj⟩ ⟨i,hi⟩ else ⟨0,hm⟩
  else ⟨0,hm⟩

theorem restore (hm : 0 < m) (T : Pattern m N x) : read N x (rows hm T) = T := by
  funext j i
  simp only [read,rows,dite_eq_left j.isLt,dite_eq_left i.isLt,Fin.eta]

def sub (Y : H Q) (t : Fin r → Fin m) : Mat r :=
  Matrix.of fun i j ↦ extend Y (t i) j.val

def tableau (Q : Form (Fin m) b) (T : Pattern m N x) (Y : H Q) :=
  ∏ j, (sub Y (T j)).det

theorem as_tableau (x : Fin n → ℕ) (N : ℕ) (T : Rows m) :
    SiegelColumns.coefficient Q x N T = tableau Q (read N x T) := by
  ext Y
  rw [SiegelColumns.coefficient,word,← Fin.prod_univ_eq_prod_range]
  rfl

theorem span (hm : 0 < m) (x : Dominant n) :
    space Q x = Submodule.span ℂ (Set.range (tableau (N := ∑ i, x.val i) (x := x.val) Q)) := by
  rw [space]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨T,rfl⟩
    exact ⟨_,(as_tableau _ _ T).symm⟩
  rintro _ ⟨T,rfl⟩
  exact ⟨rows hm T,by rw [as_tableau,restore]⟩

theorem finite (hm : 0 < m) (Q : Form (Fin m) b) (x : Dominant n) :
    FiniteDimensional ℂ (space Q x) := by
  rw [span hm x]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

end BMSZ.Theory.SiegelTableau
