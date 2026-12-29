import CombUnipotent.Annihilator.TraceExpansion
import CombUnipotent.Annihilator.TraceFlag

/-! # The highest degree of each central trace as a power sum of weights -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

open LieAlgebra LieModule
variable (K : D.InvariantForm)
open Arrays
variable {ι : Type} (b : Basis ι ℂ B.b)
  {n : ℕ} {M : Fibre D.U} (e : Basis (Fin n) ℂ M.V)
  {t : Dual ℂ (B.Weight → ℂ)} {d : ℕ}

theorem trace_power (h : Flag.Short t d) :
    t (R.topMap b (traceElement K e d).val) =
      t (fun μ ↦ Matrix.trace (R.matrixSymbol K e μ ^ d)) := by
  have he : (fun μ ↦ Matrix.trace (R.matrixSymbol K e μ ^ d)) =
      ∑ i, fun μ ↦ (R.matrixSymbol K e μ ^ d) i i := by
    ext μ
    rw [Finset.sum_apply]
    rfl
  change t (R.topMap b (Matrix.trace (universalMatrix K e ^ d))) = _
  rw [he,Matrix.trace,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa [Matrix.diag,word] using R.symbol_power K b e h d [] (by simp) i i

variable {Q : R.Lattice}
theorem matrix_moments {w : Fin n → Q.Q}
    (hw : ∀ H : B.h, Triangular e (M.d (D.gen H.val)) (fun i ↦ (w i).val H))
    (μ : B.Weight) (d : ℕ) :
    Matrix.trace (R.matrixSymbol K e μ ^ d) =
      ∑ i, (B.weightEval (R.dualElement K (w i).val) ^ d) μ := by
  let H := R.dualElement K μ
  let X := M.d (D.gen H.val)
  have ht : Triangular e (X ^ d) (fun i ↦ ((w i).val H) ^ d) := by
    induction d with
    | zero => simpa using Triangular.scalar e (1 : ℂ)
    | succ d ih =>
      rw [pow_succ]
      simpa only [pow_succ] using ih.mul (hw H)
  change Matrix.trace (LinearMap.toMatrix e e X ^ d) = _
  rw [LinearMap.toMatrix_pow,← LinearMap.trace_eq_matrix_trace,ht.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.pow_apply]
  exact congrArg (· ^ d) (R.dualElement_symm K (w i).val μ)

/-- Test the shifted highest coefficients with a functional annihilating
properly smaller degrees. Repeated weights are repeated in the sum. -/
theorem trace_symbol {s : Multiset Q.Q} (hw : WeightsOf (B := B) Q.Q M s)
    (h : Flag.Short t d) :
    ∃ z : Subalgebra.center ℂ D.U, t (R.topMap b z.val) =
      (s.map fun δ ↦ t (B.weightEval (R.dualElement K δ.val) ^ d)).sum := by
  obtain ⟨m,f,w,rfl,ht⟩ := hw
  refine ⟨traceElement K f d,?_⟩
  have he : (fun μ ↦ Matrix.trace (R.matrixSymbol K f μ ^ d)) =
      ∑ i, B.weightEval (R.dualElement K (w i).val) ^ d := by
    ext μ
    rw [Finset.sum_apply]
    exact R.matrix_moments K f (w := w) ht μ d
  rw [R.trace_power K b f h,he,map_sum]
  simp only [Finset.sum,Multiset.map_map,Function.comp_def]

end Flag.Roots
end BMSZ.Counting.Continuation.AV
