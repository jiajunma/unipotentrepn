import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases

/-! # Coordinate transport and the two generating paths -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix

theorem one_one_metric :
    Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) (Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (1 : ℂ)) (fun _ : Fin 1 ↦ (-1 : ℂ)))) = !![(1 : ℂ), 0; 0, -1] := by
  have h0 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 0 = Sum.inl 0 := rfl
  have h1 : (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2).symm 1 = Sum.inr 0 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply, Matrix.diagonal_apply, h0, h1]

theorem reindex_continuous {ι κ : Type} (e : ι ≃ κ) :
    Continuous (Matrix.reindex e e : Matrix ι ι ℂ → Matrix κ κ ℂ) := by
  have h : Continuous (fun (M : Matrix ι ι ℂ) (i j : κ) => M (e.symm i) (e.symm j)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_apply (e.symm j)).comp (continuous_apply (e.symm i))
  exact h

theorem image_periodic {G H : Type} [Group G] [Group H] (S : Subgroup G) (p : ℝ → G)
    (hp : ∀ t, p t ∈ S) (r : S →* H) (a : ℝ) (h : ∀ t, p (t + a) = p t) (t : ℝ) :
    r ⟨p (t + a), hp (t+a)⟩ = r ⟨p t, hp t⟩ := by exact congrArg r (Subtype.ext (h t))

end BMSZ.Theory.Paper.JAMS.RankTwo
