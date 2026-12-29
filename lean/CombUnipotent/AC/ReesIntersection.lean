import CombUnipotent.AC.ReesAxis

/-! # The final intersection lies in the product
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) (I : Submodule R M)

theorem late_intersection (n : ℕ) (he : I.comap (f ^ (n+1)) = I.comap (f ^ n)) :
  I ⊓ (f ^ (n+1)).range ≤ I.map f := by
  intro x hx
  rcases hx.2 with ⟨y, hy⟩
  have hyI : y ∈ I.comap (f ^ (n + 1)) := by
    show (f ^ (n + 1)) y ∈ I
    rw [hy]
    exact hx.1
  rw [he] at hyI
  have hyIn : (f ^ n) y ∈ I := hyI
  refine ⟨(f ^ n) y, hyIn, ?_⟩
  rw [pow_succ'] at hy
  exact hy

end BMSZ.AC.Rees
