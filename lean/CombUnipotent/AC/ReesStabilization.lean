import CombUnipotent.AC.ReesAxis

/-! # Noetherian stabilization at a finite power
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M) (I : Submodule R M)

theorem preimages_full [IsNoetherian R M]
    (hm : Monotone (fun n : ℕ ↦ I.comap (f ^ n))) :
  ∃ n : ℕ, saturation f I = I.comap (f ^ n) ∧ I.comap (f ^ (n+1)) = I.comap (f ^ n) := by
  let g : ℕ →o Submodule R M := ⟨fun n ↦ I.comap (f ^ n), hm⟩
  obtain ⟨n, e⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian R M) g
  refine ⟨n, ?_, (e (n + 1) (Nat.le_succ n)).symm⟩
  change (⨆ m, g m) = g n
  refine le_antisymm (iSup_le fun m ↦ ?_) (le_iSup g n)
  rcases le_total m n with h | h
  · exact g.monotone h
  · exact (e m h).ge

end BMSZ.AC.Rees
