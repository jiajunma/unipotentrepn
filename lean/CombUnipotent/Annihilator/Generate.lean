import CombUnipotent.Annihilator.SpringerSpace

/-! # Generation and intersections of simple subspaces -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV

open Module Flag.Roots
open scoped Classical

variable {G E F : Type} [Group G] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F]
    {ρ : Representation ℂ G E} {τ : Representation ℂ G F}
    {U : Submodule ℂ E} {V : Submodule ℂ F}


namespace Spread

/-- The linear span of all translates of a subspace. -/
def span (ρ : Representation ℂ G E) (U : Submodule ℂ E) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun a : G × U ↦ ρ a.1 a.2.val)

theorem le (ρ : Representation ℂ G E) (U : Submodule ℂ E) : U ≤ span ρ U := by
  intro x hx
  exact Submodule.subset_span ⟨(1,⟨x,hx⟩),by simp⟩

theorem stable (ρ : Representation ℂ G E) (U : Submodule ℂ E) : Preserves ρ (span ρ U) := by
  intro g x hx
  unfold span at hx ⊢
  induction hx using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨⟨k,y⟩,rfl⟩ := hx
    exact Submodule.subset_span ⟨(g*k,y),by
      change ρ (g*k) y.val = ρ g (ρ k y.val)
      rw [map_mul,mul_apply_eq_comp]⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem minimal {W : Submodule ℂ E} (h : Preserves ρ W) (hu : U ≤ W) : span ρ U ≤ W := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g,x⟩,rfl⟩
  exact h g _ (hu x.prop)

theorem simple {W : Submodule ℂ E} (h : SimpleSpace ρ W) (hu : U ≤ W)
    (hn : U ≠ ⊥) : span ρ U = W :=
  h.2.2 _ (minimal h.2.1 hu) (stable ρ U)
    fun hz ↦ hn (bot_unique ((le ρ U).trans hz.le))

theorem containment {W : Submodule ℂ E} (h : SimpleSpace ρ U) (hw : Preserves ρ W)
    (x : E) (hu : x ∈ U) (hx : x ∈ W) (he : x ≠ 0) : U ≤ W := by
  have hs : Preserves ρ (U ⊓ W) := fun g y hy ↦ ⟨h.2.1 g y hy.1,hw g y hy.2⟩
  have hn : U ⊓ W ≠ ⊥ := (U ⊓ W : Submodule ℂ E).ne_bot_iff.mpr ⟨x,⟨hu,hx⟩,he⟩
  exact (h.2.2 _ inf_le_left hs hn).ge.trans inf_le_right

end Spread

end BMSZ.Counting.Continuation.AV
