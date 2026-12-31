import CombUnipotent.LeviExtension.PencilChainSource
import CombUnipotent.LeviExtension.PencilChainIdentity
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The specified pencil chain power reaches the target slot -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- The specified pencil chain power reaches the target slot. -/
theorem pencil_chain_target (hj : i.rev.val ≤ i.val + 1) :
    (pencilChainDeformation i z ^ (n - 1 - i.val)) (slot (Fin.last n) v) = slot i.succ v := by
  have hrev : i.rev.val = n - 1 - i.val := by
    simp [Fin.rev]
    omega
  have hisLt : i.val < n := i.isLt
  have h1 : n - 1 - i.val ≤ n - i.val := by
    omega
  have h2 : n - 1 - i.val ≤ n - i.rev.val := by
    omega
  have h3 : n - 1 - i.val ≤ n := by
    omega
  have hidx :
      (⟨n - (n - 1 - i.val),
          Nat.lt_succ_of_le (Nat.sub_le n (n - 1 - i.val))⟩ : Fin (n + 1)) =
        i.succ := by
    apply Fin.ext
    change n - (n - 1 - i.val) = i.val + 1
    omega
  calc
    (pencilChainDeformation i z ^ (n - 1 - i.val)) (slot (Fin.last n) v) =
        (shift n ^ (n - 1 - i.val)) (slot (Fin.last n) v) :=
      pencil_chain_identity (i := i) (z := z) (v := v)
        (m := n - 1 - i.val) (hi := h1) (hj := h2)
    _ = slot (⟨n - (n - 1 - i.val),
          Nat.lt_succ_of_le (Nat.sub_le n (n - 1 - i.val))⟩ : Fin (n + 1)) v :=
      pencil_chain_source (n := n) (v := v)
        (m := n - 1 - i.val) (hm := h3)
    _ = slot i.succ v := by rw [hidx]

end BMSZ.Theory.LeviExtension.Effective
