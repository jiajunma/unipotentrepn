import CombUnipotent.Howe.ScalarEvenSystem
import CombUnipotent.Howe.ScalarEvenSpan
import Mathlib.Data.Matrix.Basis

/-! # Generation of the entire coordinate algebra at even common grade -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
open scoped Classical Matrix

variable {D K : Type} [Fintype D] [DecidableEq D] (d : ℕ)
  (z : D × D → K → ℂ) (M : Submodule ℂ (K → ℂ))

/-- Twice the differential of a monomial along each elementary direction.
The last summand contains only words of strictly smaller degree. -/
def DerivativeRule : Prop :=
  ∀ {I : Type} [DecidableEq I] (U : Finset I) (w : I → D × D) (i j : D),
    (∏ t ∈ U, z (w t)) ∈ M →
    (2*(d:ℂ)-1) • (z (i,j) * ∏ t ∈ U, z (w t)) +
      (2:ℂ) • (∑ t ∈ U, z (i,(w t).2) * z ((w t).1,j) *
        ∏ p ∈ U.erase t, z (w p)) -
      (2:ℂ) • (∑ t ∈ U, Matrix.single i j (1:ℂ) (w t).1 (w t).2 •
        ∏ p ∈ U.erase t, z (w p)) ∈ M

/-- Keep the ambient set of positions fixed and induct on its active subset.
All column interchanges act on the same finite set of assignments. -/
theorem all_words (one : 1 ∈ M) (h : DerivativeRule d z M)
    {I : Type} [Fintype I] [DecidableEq I] (U : Finset I) (w : I → D × D) :
    (∏ t ∈ U, z (w t)) ∈ M := by
  revert w
  refine Finset.strongInductionOn U ?_
  intro T ih
  rcases T.eq_empty_or_nonempty with he|⟨i,hi⟩
  · exact fun _ ↦ by rw [he,Finset.prod_empty]; exact one
  let V := T.erase i
  have ht : V ⊂ T := Finset.erase_ssubset hi
  have hn : i ∉ V := Finset.notMem_erase _ _
  have hu : insert i V = T := Finset.insert_erase hi
  let σ := fun (t : I) (w : I → D × D) (j : I) ↦ ((w j).1,(w (Equiv.swap i t j)).2)
  let v := fun w : I → D × D ↦ ∏ j ∈ T, z (w j)
  apply in_subspace d V σ v M
  intro w
  have hs (t : I) (hV : t ∈ V) :
      v (σ t w) = z ((w i).1,(w t).2) * z ((w t).1,(w i).2) *
        ∏ p ∈ V.erase t, z (w p) := by
    have he := word_switch z V i hn t hV w
    rw [hu] at he
    exact he
  have hv : v w = z ((w i).1,(w i).2) * ∏ p ∈ V, z (w p) := by
    have he := Finset.prod_insert (f := fun j ↦ z (w j)) hn
    rw [hu] at he
    exact he
  rw [hv,Finset.sum_congr rfl hs]
  have hd := h V w (w i).1 (w i).2 (ih V ht w)
  exact (M.sub_mem_iff_left (M.smul_mem (2:ℂ) (M.sum_mem fun t _ ↦
    M.smul_mem _ (ih (V.erase t) (Finset.ssubset_of_subset_of_ssubset
      (Finset.erase_subset _ _) ht) w)))).mp hd

/-- No algebraic independence of the matrix entries is needed. -/
theorem algebra_le (one : 1 ∈ M) (h : DerivativeRule d z M) :
    (Algebra.adjoin ℂ (Set.range z)).toSubmodule ≤ M := by
  apply words_span
  intro I _ w
  exact all_words d z M one h Finset.univ w

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
