import CombUnipotent.AC.ReesAxis

/-! # Stability under the remaining parameter
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (s t : End R M)

theorem range_stable (h : Commute s t) (x : M) (hx : x ∈ t.range) :
  s x ∈ t.range := by
  obtain ⟨y, hy⟩ := hx
  refine ⟨s y, ?_⟩
  calc
    t (s y) = s (t y) := congrArg (fun a : End R M => a y) h.eq.symm
    _ = s x := by rw [hy]

end BMSZ.AC.Rees
