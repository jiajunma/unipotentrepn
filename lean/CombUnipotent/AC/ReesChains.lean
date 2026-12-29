import CombUnipotent.AC.ReesAxis

/-! # Opposite filtrations by preimages and by powers
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) (I : Submodule R M)

theorem preimages_mono (hi : ∀ x ∈ I, f x ∈ I) :
  Monotone (fun n : ℕ ↦ I.comap (f ^ n)) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  change (f ^ (n + 1)) x ∈ I
  rw [pow_succ', mul_apply_eq_comp]
  exact hi _ hx

theorem powers_antitone :
  Antitone (fun n : ℕ ↦ I ⊓ (f ^ (n+1)).range) := by
  apply antitone_nat_of_succ_le
  intro n x hx
  refine ⟨hx.1, ?_⟩
  rcases hx.2 with ⟨y, hy⟩
  refine ⟨f y, ?_⟩
  exact (congrArg (fun g : End R M => g y) (pow_succ f (n + 1))).symm.trans hy

end BMSZ.AC.Rees
