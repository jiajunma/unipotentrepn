import CombUnipotent.AC.ReesCuts

/-! # Representatives in the increasing filtration
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) (I : Submodule R M)

theorem onto_preimage (n : ℕ) (x : M) (hx : x ∈ up f I (n+1)) :
  ∃ y : M, (f^(n+1)) y ∈ I ∧ x - y ∈ up f I n := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  refine ⟨v, hv, ?_⟩
  rw [add_sub_cancel_right]
  exact Submodule.mem_sup_left hu

end BMSZ.AC.Rees
