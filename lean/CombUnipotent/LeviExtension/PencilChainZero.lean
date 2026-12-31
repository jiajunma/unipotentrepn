import CombUnipotent.LeviExtension.PencilChainEntry
import CombUnipotent.LeviExtension.PencilChainMatrix
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Both lift summands vanish on the shifted chain vector -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- Both lift summands vanish on the shifted chain vector. -/
theorem pencil_chain_zero (i : Fin n) (v : V) (m : ℕ) (hi : m < n - i.val) (hj : m < n - i.rev.val) : pencilChainMatrix i ((shift n ^ m) (slot (Fin.last n) v)) = 0 := by
  have hm : m ≤ n := by omega
  have hni : m ≠ n - i.val := by omega
  have hnr : m ≠ n - i.rev.val := by omega
  have h1 := pencil_chain_entry i v m hm
  have h2 := pencil_chain_entry i.rev v m hm
  rw [if_neg hni] at h1
  rw [if_neg hnr] at h2
  simp [pencilChainMatrix, h1, h2]

end BMSZ.Theory.LeviExtension.Effective
