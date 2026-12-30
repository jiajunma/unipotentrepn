import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The span of all coordinate words -/

namespace BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
open scoped Classical Matrix

/-- Finite products over arbitrary finite index sets span the generated algebra. -/
theorem words_span {P K : Type} (z : P → K → ℂ) (M : Submodule ℂ (K → ℂ))
    (h : ∀ (ι : Type) [Fintype ι] (w : ι → P), (∏ t, z (w t)) ∈ M) :
  (Algebra.adjoin ℂ (Set.range z)).toSubmodule ≤ M := by
  classical
  rw [Algebra.adjoin_eq_span]
  apply Submodule.span_le.mpr
  intro u hu
  change u ∈ Submonoid.closure (Set.range z) at hu
  have rep : ∃ (ι : Type) (t : Fintype ι) (w : ι → P),
      u = ∏ j ∈ @Finset.univ ι t, z (w j) := by
    induction hu using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      refine ⟨Unit, inferInstance, fun _ ↦ p, ?_⟩
      simp
    | one =>
      refine ⟨Empty, inferInstance, Empty.elim, ?_⟩
      simp
    | mul x y _ _ ih jh =>
      obtain ⟨ι, t, w, rfl⟩ := ih
      obtain ⟨κ, t', w', rfl⟩ := jh
      letI : Fintype ι := t
      letI : Fintype κ := t'
      refine ⟨ι ⊕ κ, inferInstance, Sum.elim w w', ?_⟩
      exact (Fintype.prod_sum_type (fun j ↦ z (Sum.elim w w' j))).symm
  obtain ⟨ι, t, w, rfl⟩ := rep
  exact @h ι t w

end BMSZ.Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Scalar.Orthogonal
