import CombUnipotent.LeviExtension.PencilChainZero
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The deformation and shift powers agree along the top string -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- The deformation and shift powers agree along the top string. -/
theorem pencil_chain_identity (m : ℕ) (hi : m ≤ n - i.val) (hj : m ≤ n - i.rev.val) :
    (pencilChainDeformation i z ^ m) (slot (Fin.last n) v) =
      (shift n ^ m) (slot (Fin.last n) v) := by
  revert hi hj
  induction m with
  | zero =>
      intro hi hj
      simp
  | succ m ih =>
      intro hi hj
      have him : m ≤ n - i.val := le_trans (Nat.le_succ m) hi
      have hjm : m ≤ n - i.rev.val := le_trans (Nat.le_succ m) hj
      have him' : m < n - i.val := Nat.lt_of_succ_le hi
      have hjm' : m < n - i.rev.val := Nat.lt_of_succ_le hj
      have h := ih him hjm
      rw [pow_succ', pow_succ']
      change pencilChainDeformation i z
          ((pencilChainDeformation i z ^ m) (slot (Fin.last n) v)) =
        shift n ((shift n ^ m) (slot (Fin.last n) v))
      rw [h]
      simp only [pencilChainDeformation, LinearMap.add_apply, LinearMap.smul_apply]
      rw [pencil_chain_zero i v m him' hjm', smul_zero, add_zero]

end BMSZ.Theory.LeviExtension.Effective
