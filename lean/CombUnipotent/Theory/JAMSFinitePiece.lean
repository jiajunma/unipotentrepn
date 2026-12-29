import CombUnipotent.Theory.JAMSCharacter
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Finite-dimensional subspaces invariant under the original Lie action -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open UniversalEnvelopingAlgebra

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Only the indicated invariant subspace has to be finite-dimensional. -/
def FinitePiece (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V) : Prop :=
  ∃ S : Submodule ℂ V, S ≠ ⊥ ∧ FiniteDimensional ℂ S ∧
    ∀ x : Family.linear.Lie n, ∀ v ∈ S, d (ι ℂ x) v ∈ S

theorem finite_piece_top [Nontrivial V] [FiniteDimensional ℂ V]
    (d : Family.linear.U n →ₐ[ℂ] Module.End ℂ V) : FinitePiece d :=
  ⟨⊤, top_ne_bot, inferInstance, fun _ _ _ ↦ Submodule.mem_top⟩

end BMSZ.Theory.Paper.JAMS
