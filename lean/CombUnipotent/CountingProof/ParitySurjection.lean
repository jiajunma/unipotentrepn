import CombUnipotent.CountingProof.NeutralParity

/-! # Extension by zero on the complementary rows
-/

noncomputable section

namespace BMSZ.Counting.Neutral
open Module

open BMSZ.Orbit
open scoped Classical

theorem restrict_rows_surjective {V : Type*} [AddCommGroup V] [Module ℂ V] (A : Triple V) {xs : DualPart} (u : V ≃ₗ[ℂ] Strings xs) (hu : Intertwines A (strings xs) u.toLinearMap) (hp : ∀ d ∈ xs, 0 < d) (p : ℕ) :
  Function.Surjective (fun (x : ↥(paritySum A p)) (j : {i : Fin xs.length // xs.get i % 2 = p}) ↦ u x.val j.val) := by
  intro y
  let z : Strings xs := fun i =>
    if h : xs.get i % 2 = p then y ⟨i, h⟩ else 0
  have hx : u.symm z ∈ paritySum A p := by
    refine (parity_mem_iff (A := A) (u := u) hu hp p _).mpr ?_
    intro i hi
    rw [u.apply_symm_apply]
    dsimp only [z]
    rw [dif_neg hi]
  refine ⟨⟨u.symm z, hx⟩, ?_⟩
  funext j
  change u (u.symm z) j.val = y j
  rw [u.apply_symm_apply]
  simp only [z, dif_pos j.property]

end BMSZ.Counting.Neutral
