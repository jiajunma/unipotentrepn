import CombUnipotent.Symmetric.MarkedBorelEntries
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Finset.Sort

/-! # The matrix positions in a solvable algebra containing the diagonal form a partial order -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] [CharZero K]

theorem no_opposites {L : Type*} [LieRing L] [LieAlgebra K L] (h : IsSolvable L)
    (x y : L) (hx : ⁅⁅x, y⁆, x⁆ = (2 : K) • x) (hy : ⁅⁅y, x⁆, y⁆ = (2 : K) • y) :
    x = 0 := by
  have step (D : LieIdeal K L) (a b : L) (ha : a ∈ D) (hab : ⁅a, b⁆ ∈ D)
      (he : ⁅⁅a, b⁆, a⁆ = (2 : K) • a) : a ∈ ⁅D, D⁆ := by
    have hm := LieSubmodule.lie_mem_lie hab ha
    rw [he] at hm
    simpa only [inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0)] using!
      (⁅D, D⁆ : LieIdeal K L).smul_mem (2 : K)⁻¹ hm
  have all (k : ℕ) :
      let D := derivedSeries K L k
      x ∈ D ∧ y ∈ D ∧ ⁅x, y⁆ ∈ D ∧ ⁅y, x⁆ ∈ D := by
    induction k with
    | zero => exact ⟨trivial, trivial, trivial, trivial⟩
    | succ k ih =>
      obtain ⟨a, b, c, d⟩ := ih
      rw [derivedSeries_def, derivedSeriesOfIdeal_succ]
      exact ⟨step _ _ _ a c hx, step _ _ _ b d hy, LieSubmodule.lie_mem_lie a b,
        LieSubmodule.lie_mem_lie b a⟩
  obtain ⟨k, hk⟩ := (isSolvable_iff K L).mp h
  have hm := (all k).1
  rwa [hk, LieSubmodule.mem_bot] at hm

theorem finite_numbering {α : Type*} [Fintype α] {n : ℕ} (hn : Fintype.card α = n)
    (r : α → α → Prop) (hr : ∀ i, r i i)
    (ht : ∀ i j k, r i j → r j k → r i k) (ha : ∀ i j, r i j → r j i → i = j) :
    ∃ a : α ≃ Fin n, ∀ i j, r i j → a i ≤ a j := by
  let : PartialOrder α := { le := r, le_refl := hr, le_trans := ht, le_antisymm := ha }
  let : Fintype (LinearExtension α) := ‹Fintype α›
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension α) (k := n) hn).symm
  let u : α ≃ LinearExtension α := ⟨id, id, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨u.trans e.toEquiv, fun _ _ h ↦ e.monotone ((toLinearExtension (α := α)).monotone h)⟩

variable {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}
  (B : Basis (Fin n) K V) (H : LieSubalgebra K (End K V))

theorem unit_antisymm (hs : IsSolvable H) (i j : Fin n)
    (h : matrixUnit B i j ∈ H) (g : matrixUnit B j i ∈ H) : i = j := by
  by_contra hn
  have e := no_opposites (K := K) hs ⟨_, h⟩ ⟨_, g⟩
    (Subtype.ext (by
      change ⁅⁅matrixUnit B i j, matrixUnit B j i⁆, matrixUnit B i j⁆ =
        (2 : K) • matrixUnit B i j
      rw [opposite_bracket, diagonal_bracket B hn]))
    (Subtype.ext (by
      change ⁅⁅matrixUnit B j i, matrixUnit B i j⁆, matrixUnit B j i⁆ =
        (2 : K) • matrixUnit B j i
      rw [opposite_bracket, diagonal_bracket B (Ne.symm hn)]))
  exact matrixUnit_ne_zero B i j (congrArg Subtype.val e)

theorem support_order (hd : diagonalLie B ≤ H) (hs : IsSolvable H) :
    ∃ a : Equiv.Perm (Fin n), ∀ i j, matrixUnit B i j ∈ H → a i ≤ a j := by
  apply finite_numbering (Fintype.card_fin n) (fun i j ↦ matrixUnit B i j ∈ H)
    (fun i ↦ hd (proj_mem B i)) _ (unit_antisymm B H hs)
  intro i j k hij hjk
  by_cases e : i = k
  · subst k
    exact hd (proj_mem B i)
  rw [← unit_bracket B e j]
  exact H.lie_mem hij hjk

end BMSZ.Counting.Symmetric.Marked.Cartan
