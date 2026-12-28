import CombUnipotent.Theory.SiegelTableauLift

/-! # Triangular differentiation for arbitrary row selections -/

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

open SiegelPrincipalWord

variable (h : n ≤ m) (x : Fin n → ℕ) (N : ℕ) (T : Rows m)

theorem factor (Z : Mat m) (u : SiegelPrincipalWord.Upper X) (t : ℝ) :
    lifted h x N T (Z + t • (Z*X)) =
      lifted h x N T Z * ∏ j ∈ Finset.range N,
        (1 + t • corner ((bound x j).trans h) X).det := by
  have he (j) : select (T j) (t • (Z*X)) = t • select (T j) (Z*X) := rfl
  simp only [lifted,map_add,he,select_mul,perturb _ _ u,Matrix.det_mul,
    Finset.prod_mul_distrib]

theorem derivative (Z : Mat m) (u : SiegelPrincipalWord.Upper X) :
    δ true X (lifted h x N T) Z = traceSum h x N X * lifted h x N T Z := by
  have ht : HasDerivAt (fun t : ℝ ↦ Z + t • (Z*X)) (Z*X) 0 := by
    simpa only [id_eq,one_smul] using! (((hasDerivAt_id (0:ℝ)).smul_const (Z*X)).const_add Z)
  have hf := ((((SiegelTableau.smooth h x N T).differentiable (by simp) _).hasFDerivAt
    ).restrictScalars ℝ).comp_hasDerivAt 0 ht
  have hd := (variation h x N X).const_mul (lifted h x N T Z)
  simp only [zero_smul,add_zero] at hf
  simp only [← factor h x N T Z u] at hd
  rw [mul_comm]
  exact hf.unique hd

theorem eigen (hu : Q.Jᴴ = Q.T) (p : Paired Q) (i j : Fin m) (hij : i ≤ j) :
    A Q true i j (SiegelColumns.coefficient Q x N T) =
      traceSum h x N (Q.root i j) • SiegelColumns.coefficient Q x N T := by
  have e := extends_coeff Q h x N T
  ext Y
  change D Q true (Q.root i j) _ Y = _
  rw [← (applies hu true (Q.skew i j) e).eqn,
    SiegelTableau.derivative _ _ _ _ _ (upper p hij),e.eqn]
  rfl

end BMSZ.Theory.SiegelTableau
