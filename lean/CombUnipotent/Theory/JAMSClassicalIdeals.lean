import CombUnipotent.Theory.JAMSDagger
import Mathlib.Algebra.Lie.Solvable

/-! # Splitting Lie ideals in the matrix adjoint representation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open LieAlgebra LieModule

theorem matrix_ideal_lift {f : Family} {n : ℕ} (I : LieIdeal ℂ (f.Lie n)) (v : f.Lie n) :
    ∃ w : f.Lie n, v - w ∈ I ∧ ∀ x : f.Lie n, ⁅x, w⁆ ∈ I → ⁅x, w⁆ = 0 := by
  let P := AdjointSpace.lieModel f n
  let K : Submodule ℂ P.V := I.toSubmodule
  obtain ⟨w, hw, hdiff⟩ := orthogonal_lift K v
  refine ⟨w, hdiff, ?_⟩
  intro x hx
  exact orthogonal_fixed K (P.d x) (P.d (dagger x)) (P.adj x)
    (fun y hy ↦ I.lie_mem (x := dagger x) hy) w hw hx

theorem central_derived_commute {L : Type} [LieRing L] [LieAlgebra ℂ L] (lift : ∀ (I : LieIdeal ℂ
    L) (v : L), ∃ w : L, v - w ∈ I ∧ ∀ x : L, ⁅x, w⁆ ∈ I → ⁅x, w⁆ = 0) (I : LieIdeal ℂ L) (h : ⁅I,
    I⁆ ≤ LieAlgebra.center ℂ L) {x y : L} (hx : x ∈ I) (hy : y ∈ I) :
    ⁅x, y⁆ = 0 := by
  obtain ⟨w, hw, hz⟩ := lift ⁅I, I⁆ y
  have hle : ⁅I, I⁆ ≤ I := by
    apply LieSubmodule.lie_le_left
  have hwI : w ∈ I := by
    have hh : y - (y - w) ∈ I := I.sub_mem hy (hle hw)
    rw [sub_sub_cancel] at hh
    exact hh
  have hxw : ⁅x, w⁆ = 0 := hz x (LieSubmodule.lie_mem_lie hx hwI)
  have hc : ⁅x, y - w⁆ = 0 :=
    (LieModule.mem_maxTrivSubmodule ℂ L L (y - w)).mp (h hw) x
  rw [lie_sub, hxw, sub_zero] at hc
  exact hc

theorem commuting_ideal_central {L : Type} [LieRing L] [LieAlgebra ℂ L] (lift : ∀ (I : LieIdeal ℂ
    L) (v : L), ∃ w : L, v - w ∈ I ∧ ∀ x : L, ⁅x, w⁆ ∈ I → ⁅x, w⁆ = 0) (I : LieIdeal ℂ L) (h : ∀ {x
    y : L}, x ∈ I → y ∈ I → ⁅x,y⁆ = 0) :
    I ≤ LieAlgebra.center ℂ L := by
  intro y hy
  apply (LieModule.mem_maxTrivSubmodule ℂ L L y).mpr
  intro x
  obtain ⟨w, hw, hz⟩ := lift I x
  have hwy : ⁅y, w⁆ ∈ I := by
    rw [← lie_skew]
    exact I.neg_mem (I.lie_mem hy)
  have hsub := h hy hw
  rw [lie_sub, hz y hwy, sub_zero] at hsub
  rw [← lie_skew, hsub, neg_zero]

theorem solvable_step_descent {L : Type} [LieRing L] [LieAlgebra ℂ L] (step : ∀ I : LieIdeal ℂ L,
    ⁅I, I⁆ ≤ LieAlgebra.center ℂ L → I ≤ LieAlgebra.center ℂ L) (I : LieIdeal ℂ L) [IsSolvable I] :
    I ≤ LieAlgebra.center ℂ L := by
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable ℂ I
  have h : ∀ r : ℕ, derivedSeriesOfIdeal ℂ L r I ≤ LieAlgebra.center ℂ L →
      I ≤ LieAlgebra.center ℂ L := by
    intro r
    induction r with
    | zero =>
      intro hr
      exact hr
    | succ r ih =>
      intro hr
      rw [LieAlgebra.derivedSeriesOfIdeal_succ] at hr
      exact ih (step _ hr)
  apply h k
  rw [(I.derivedSeries_eq_bot_iff k).mp hk]
  exact bot_le

end BMSZ.Theory.Paper.JAMS.Family
