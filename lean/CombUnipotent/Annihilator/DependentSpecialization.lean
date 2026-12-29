import CombUnipotent.Annihilator.SingularMatrix
import CombUnipotent.Annihilator.TestingColumns
import CombUnipotent.Annihilator.DualColumns

/-! # Specializing dependence of a finite polynomial family
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module Polynomial
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I]

theorem dependent_at_zero {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : ℂ → I → V)
    (hp : ∀ i (l : Dual ℂ V), ∃ p : ℂ[X], ∀ z, p.eval z = l (f z i))
    (t : ℕ → ℂ) (ht : Function.Injective t)
    (h : ∀ n, ¬ LinearIndependent ℂ (f (t n))) :
    ¬ LinearIndependent ℂ (f 0) := by
  intro hf
  obtain ⟨L,hL⟩ := dual_columns (f 0) hf
  have hv (i j : I) : ∃ p : ℂ[X], ∀ z, p.eval z = L (f z j) i :=
    hp j ((LinearMap.proj i).comp L)
  choose p he using hv
  let P : Matrix I I ℂ[X] := Matrix.of p
  have hev (z : ℂ) : P.map (Polynomial.eval z) = Matrix.of (fun i j ↦ L (f z j) i) := by
    ext i j
    exact he i j z
  have hz : (P.map (Polynomial.eval 0)).det = 0 := by
    apply singular_at_zero _ t ht
    intro n
    have hn := h n
    rw [Fintype.linearIndependent_iff] at hn
    push Not at hn
    obtain ⟨v,e,j,hj⟩ := hn
    refine ⟨v, fun h0 ↦ hj (congrFun h0 j), ?_⟩
    rw [hev, matrix_of_columns, e, map_zero]
  rw [hev, hL, Matrix.det_one] at hz
  exact one_ne_zero hz

end BMSZ.Counting.Continuation.AV.StringOperator
