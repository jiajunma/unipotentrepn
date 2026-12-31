import CombUnipotent.LeviExtension.PencilChainEntry
import CombUnipotent.LeviExtension.PencilChainLimit
import CombUnipotent.LeviExtension.PencilChainDeformation
import CombUnipotent.LeviExtension.PencilChainLift

/-! # The chain sum reduces to its single surviving index -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- The chain sum reduces to its single surviving index. -/
theorem pencil_chain_sum (i : Fin n) (z : ℂ) (v : V) (hj : i.rev.val ≤ i.val + 1) :
    (∑ m ∈ Finset.range (n + 1), (pencilChainDeformation i z ^ (n - m)) (pencilChainLift i ((shift n ^ m) (slot (Fin.last n) v)))) =
      (pencilChainDeformation i z ^ (n - 1)) (slot (Fin.last n) v) := by
  classical
  have hi : i.val < n := i.isLt
  have hm0 : n - i.val ≤ n := by omega
  have hexp : n - (n - i.val) = i.val := by omega
  calc
    _ = (pencilChainDeformation i z ^ (n - (n - i.val)))
          (pencilChainLift i ((shift n ^ (n - i.val))
            (slot (Fin.last n) v))) := by
      refine Finset.sum_eq_single (n - i.val) ?_ ?_
      · intro m hm hne
        have hmle : m ≤ n := by
          have hmr : m < n + 1 := Finset.mem_range.mp hm
          omega
        rw [pencil_chain_entry i v m hmle, if_neg hne]
        simp
      · intro hnot
        exfalso
        exact hnot (Finset.mem_range.mpr (by omega))
    _ = (pencilChainDeformation i z ^ i.val) (slot i.succ v) := by
      rw [pencil_chain_entry i v (n - i.val) hm0, if_pos rfl, hexp]
    _ = (pencilChainDeformation i z ^ (n - 1)) (slot (Fin.last n) v) :=
      pencil_chain_limit i z v hj

end BMSZ.Theory.LeviExtension.Effective
