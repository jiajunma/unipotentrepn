import CombUnipotent.LeviExtension.PencilStringSplit
import CombUnipotent.LeviExtension.PencilChainScaling
import CombUnipotent.LeviExtension.PencilChainSum
import CombUnipotent.LeviExtension.PencilChainTrace
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # The deformation power satisfies the chain identity -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (v : V)

/-- The deformation power satisfies the chain identity. -/
theorem pencil_chain_formula (hi : i.val ≤ i.rev.val + 1) (hj : i.rev.val ≤ i.val + 1) : (pencilChainDeformation i z ^ (n + 1)) (slot (Fin.last n) v) = z ^ 2 • (pencilChainDeformation i z ^ (n - 1)) (slot (Fin.last n) v) := by
  have hpow : ∀ (k : ℕ) (j : Fin (n + 1)) (x : V), k ≤ j.val →
      (shift n ^ k) (slot j x) =
        slot (⟨j.val - k, lt_of_le_of_lt (Nat.sub_le j.val k) j.isLt⟩ : Fin (n + 1)) x := by
    intro k
    induction k with
    | zero =>
        intro j x hj
        have hindex :
            (⟨j.val - 0, lt_of_le_of_lt (Nat.sub_le j.val 0) j.isLt⟩ : Fin (n + 1)) = j := by
          apply Fin.ext
          simp
        rw [hindex]
        simp
    | succ k ih =>
        intro j x hj
        have hjlt := j.isLt
        have hjpos : 0 < j.val := by omega
        let l : Fin n := ⟨j.val - 1, by omega⟩
        have hjl : l.succ = j := by
          apply Fin.ext
          change j.val - 1 + 1 = j.val
          omega
        have hs : shift n (slot j x) = slot l.castSucc x := by
          rw [← hjl]
          exact StringSpace.lower (n := n) l x
        have hk' : k ≤ (l.castSucc : Fin (n + 1)).val := by
          change k ≤ j.val - 1
          omega
        rw [pow_succ]
        change (shift n ^ k) (shift n (slot j x)) = _
        rw [hs, ih (l.castSucc) x hk']
        apply congrArg (fun r : Fin (n + 1) => slot r x)
        apply Fin.ext
        change (j.val - 1) - k = j.val - (k + 1)
        omega
  have htop : (shift n ^ n) (slot (Fin.last n) v) =
      slot (0 : Fin (n + 1)) v := by
    have h := hpow n (Fin.last n) v (by simp)
    have hindex :
        (⟨(Fin.last n).val - n,
          lt_of_le_of_lt (Nat.sub_le (Fin.last n).val n) (Fin.last n).isLt⟩ : Fin (n + 1)) =
          (0 : Fin (n + 1)) := by
      apply Fin.ext
      simp
    rw [hindex] at h
    exact h
  have h0 : (shift n ^ (n + 1)) (slot (Fin.last n) v) = 0 := by
    rw [pow_succ']
    change shift n ((shift n ^ n) (slot (Fin.last n) v)) = 0
    rw [htop]
    exact StringSpace.first (n := n) v
  have hs := pencil_string_split
    (V := Fin (n + 1) → V) (n := n)
    (X := pencilChainDeformation (V := V) i z) (Y := shift n)
    (v := slot (Fin.last n) v)
    (A := pencilChainLift i) (B := pencilChainLift i.rev)
    (c := z ^ 2 / 2)
    (h := pencil_chain_scaling (V := V) i z) (h0 := h0)
  rw [pencil_chain_sum (V := V) (n := n) (i := i) (z := z) (v := v) (hj := hj),
    pencil_chain_trace (V := V) (n := n) (i := i) (z := z) (v := v) (hi := hi)] at hs
  rw [hs, smul_add, ← add_smul]
  have hc : z ^ 2 / 2 + z ^ 2 / 2 = z ^ 2 := by ring
  rw [hc]

end BMSZ.Theory.LeviExtension.Effective
