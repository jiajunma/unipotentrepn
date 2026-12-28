import CombUnipotent.Theory.MixedBoundPower

/-! # Removing a nilpotent power on a smooth irreducible action -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open scoped Classical

variable {R : Type} [Ring R] {I J K : TwoSidedIdeal R}


open Analysis.SectionTen Analysis.SectionTen.InductionStep Annihilator

variable [Algebra ℂ R] {E G : Type} [AddCommGroup E] [Module ℂ E] [Group G]
  {d : R →ₐ[ℂ] Module.End ℂ E}

theorem Power.remove {n : ℕ} (h : Power K (n+1) (ideal d))
    (hb : block d K = ⊥) : Power K n (ideal d) := by
  intro xs hx hs
  apply mem.mpr
  intro x
  apply (Submodule.eq_bot_iff _).mp hb
  intro r hr
  have hp : r * xs.prod ∈ ideal d :=
    h (r :: xs) (by simp [hx]) (by simpa using And.intro hr hs)
  have ht := mem.mp hp x
  rw [map_mul] at ht
  exact ht

theorem Power.kills {n : ℕ} (h : Power K n (ideal d))
    (hb : block d K = ⊥) : K ≤ ideal d := by
  induction n with
  | zero =>
    have he : (1:R) ∈ ideal d := h [] rfl (by simp)
    rw [(ideal d).one_mem_iff.mp he]
    exact le_top
  | succ n ih => exact ih (h.remove hb)

variable [TopologicalSpace E] [IsTopologicalAddGroup E] {t : G →* (E →L[ℂ] E)}

theorem nilpotent [PolynormableSpace ℂ E] [T2Space E] [BaireSpace E]
    (hd : Derived t d)
    (hi : Analysis.Positive.Irreducible (fun g ↦ (t g).toLinearMap))
    (hk : Fixes t d K) {n : ℕ} (hn : Power K n (ideal d)) : K ≤ ideal d := by
  rcases hi (block d K) (closed hd K) (invariant hk) with hb|ht
  · exact hn.kills hb
  exact block_top.mp ht

end BMSZ.Theory.MixedBound
