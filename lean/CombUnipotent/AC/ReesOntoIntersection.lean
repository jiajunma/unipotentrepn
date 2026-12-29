import CombUnipotent.AC.ReesCuts

/-! # Power representatives in the descending filtration
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) (I : Submodule R M)

theorem onto_intersection (n : ℕ) (x : M) (hx : x ∈ down f I n) :
  ∃ y : M, (f^(n+1)) y ∈ I ∧ x - (f^(n+1)) y ∈ down f I (n+1) := by
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y, hy⟩ := hv.2
  refine ⟨y, hy.symm ▸ hv.1, ?_⟩
  rw [← huv, hy, add_sub_cancel_right]
  exact Submodule.mem_sup_left hu

end BMSZ.AC.Rees
