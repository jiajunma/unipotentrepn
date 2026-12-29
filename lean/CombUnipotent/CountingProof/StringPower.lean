import CombUnipotent.Orbit.NeutralTriple
import CombUnipotent.Orbit.Rank

/-! # The rank of a power on a single complex string

The image of the r-th power of a shift consists of all vectors
supported on the first length minus r slots. Truncation identifies
the range with a coordinate space, including when the range is zero.
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open LinearMap Module

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

open BMSZ.Orbit StringSpace

variable {n : ℕ}

theorem shift_power (r : ℕ) (x : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    (shift n ^ r) x i =
      if h : i.val + r < n+1 then x ⟨i.val+r, h⟩ else 0 := by
  induction r generalizing i with
  | zero => rw [dite_eq_left (by omega)]; rfl
  | succ r ih =>
    rw [pow_succ', Module.End.mul_eq_comp, comp_apply]
    cases i using Fin.lastCases with
    | last => rw [StringSpace.last, dite_eq_right (by simp)]
    | cast i =>
      rw [StringSpace.cast, ih]
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_add, Nat.add_succ]

def truncateImage (n r : ℕ) :
    LinearMap.range ((shift (V := ℂ) n)^r) →ₗ[ℂ] (Fin (n+1-r) → ℂ) where
  toFun v i := v.val ⟨i.val, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem truncate_injective (n r : ℕ) : Function.Injective (truncateImage n r) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨_, x, rfl⟩ h
  apply Subtype.ext
  funext i
  change (shift n ^ r) x i = 0
  by_cases hi : i.val+r < n+1
  · exact congrFun h ⟨i.val, by omega⟩
  · rw [shift_power, dite_eq_right hi]

theorem truncate_surjective (n r : ℕ) : Function.Surjective (truncateImage n r) := by
  intro y
  let x : Fin (n+1) → ℂ := fun i ↦ if h : r ≤ i.val then y ⟨i.val-r, by omega⟩ else 0
  refine ⟨⟨(shift n ^ r) x, x, rfl⟩, ?_⟩
  funext i
  change (shift n ^ r) x ⟨i.val, by omega⟩ = y i
  rw [shift_power, dite_eq_left (by dsimp; omega)]
  simp [x]

theorem shift_rank (n r : ℕ) :
    powerRank (shift (V := ℂ) n) r = n+1-r := by
  have e := LinearEquiv.ofBijective (truncateImage n r)
    ⟨truncate_injective n r, truncate_surjective n r⟩
  rw [powerRank, e.finrank_eq, Module.finrank_pi, Fintype.card_fin]
end BMSZ.Counting.Neutral
