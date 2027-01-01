import CombUnipotent.Unitary.UFTestProper
import CombUnipotent.Unitary.UFTestClosed
import CombUnipotent.Unitary.UFTestStable
import CombUnipotent.Unitary.UFTestModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open scoped Classical

variable {G V : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V]

/-- Irreducibility forces the common kernel to vanish. -/
theorem compactTestKernel_eq_bot (U : G →* (V ≃ₗᵢ[ℂ] V)) (P : V →L[ℂ] V) (hp : P ≠ 0) (hirr : ∀ N : Submodule ℂ V, IsClosed (N : Set V) → (∀ g : G, ∀ v : V, v ∈ N → U g v ∈ N) → N = ⊥ ∨ N = ⊤) : compactTestKernel U P = ⊥ := by
  rcases hirr (compactTestKernel U P) (compactTestKernel_closed U P)
    (fun g v hv => compactTestKernel_stable U P g v hv) with h | h
  · exact h
  · exact (compactTestKernel_ne_top U P hp h).elim

end BMSZ.Theory.Paper.JAMS
