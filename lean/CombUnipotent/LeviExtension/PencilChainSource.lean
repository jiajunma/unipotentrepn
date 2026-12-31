import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Pencil chain powers descend the last slot by one row per power -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- Pencil chain powers descend the last slot by one row per power. -/
theorem pencil_chain_source (m : ℕ) (hm : m ≤ n) : (shift n ^ m) (slot (Fin.last n) v) = slot (⟨n - m, Nat.lt_succ_of_le (Nat.sub_le n m)⟩ : Fin (n + 1)) v := by
  revert hm
  induction m with
  | zero =>
      intro _
      have hidx :
          (⟨n - 0, Nat.lt_succ_of_le (Nat.sub_le n 0)⟩ : Fin (n + 1)) =
            Fin.last n := by
        apply Fin.ext
        simp
      rw [hidx, pow_zero]
      simp
  | succ k ih =>
      intro hm
      have hk : k ≤ n := by omega
      let j : Fin n := ⟨n - (k + 1), by omega⟩
      rw [pow_succ']
      change shift n ((shift n ^ k) (slot (Fin.last n) v)) = _
      rw [ih hk]
      have hindex :
          (⟨n - k, Nat.lt_succ_of_le (Nat.sub_le n k)⟩ : Fin (n + 1)) =
            j.succ := by
        apply Fin.ext
        change n - k = n - (k + 1) + 1
        omega
      rw [hindex, StringSpace.lower j v]
      have hlast :
          j.castSucc =
            (⟨n - (k + 1), by omega⟩ : Fin (n + 1)) := by
        apply Fin.ext
        change n - (k + 1) = n - (k + 1)
        rfl
      exact congrArg (fun a : Fin (n + 1) => slot a v) hlast

end BMSZ.Theory.LeviExtension.Effective
