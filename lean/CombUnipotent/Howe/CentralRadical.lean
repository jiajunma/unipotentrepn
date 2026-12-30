import CombUnipotent.Howe.CentralFunctional

/-! # The radical of the trace pairing is the maximal ideal -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.AdjointSpace Paper.JAMS.Family UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
open Counting.Continuation
variable {f : Family} {n : ℕ}

variable (χ : TypeAPacket.Character (f.U n))

def radical : TwoSidedIdeal (f.U n) :=
  TwoSidedIdeal.mk' {u | ∀ v, normalized χ (v*u) = 0}
    (by intro v; rw [mul_zero,map_zero])
    (by intro x y hx hy v; rw [mul_add,map_add,hx v,hy v,add_zero])
    (by intro x hx v; rw [mul_neg,map_neg,hx v,neg_zero])
    (by intro x y hy v; rw [← mul_assoc]; exact hy _)
    (by intro x y hx v; rw [← mul_assoc,cyclic,← mul_assoc y v x]; exact hx _)

theorem mem_radical (u : f.U n) : u ∈ radical χ ↔ ∀ v, normalized χ (v*u) = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem radical_proper : radical χ ≠ ⊤ := by
  intro h
  have e := (mem_radical χ 1).mp (by rw [h]; trivial) 1
  rw [one_mul,trace_one] at e
  exact one_ne_zero e

theorem radical_over : TypeAPacket.Over χ (radical χ) := by
  intro z hz
  rw [mem_radical]
  intro v
  rw [cyclic,trace_mul,hz,zero_mul]

theorem radical_eq : radical χ = TypeAPacket.maximal (duflo f n) χ := by
  have h := TypeAPacket.maximal_spec (duflo f n) χ
  refine le_antisymm (le_maximal χ (radical_proper χ) (radical_over χ)) ?_
  intro u hu
  rw [mem_radical]
  exact fun v ↦ trace_vanishes χ _ h.1.1 h.2 _ (TwoSidedIdeal.mul_mem_left _ v u hu)

theorem detected (u : f.U n) : u ∉ TypeAPacket.maximal (duflo f n) χ ↔
    ∃ v, normalized χ (v*u) ≠ 0 := by
  rw [← radical_eq,mem_radical,not_forall]

end BMSZ.Theory.CentralTrace
