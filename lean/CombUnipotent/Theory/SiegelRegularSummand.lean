import CombUnipotent.Theory.SiegelRegularCopy

/-! # A first translate meeting a stable submodule -/

noncomputable section

namespace BMSZ.Theory.SiegelRegular
open Module
open scoped Classical

variable {H : Type} [Group H]
  {U V W : Submodule ℂ (H → ℂ)}

theorem Stable.sup (h : Stable V) (k : Stable W) : Stable (V ⊔ W) := by
  intro g z hz
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,h g v hv,_,k g w hw,rfl⟩

theorem Simple.transfer (h : Simple U) (k : Stable V) (g : H)
    {u : H → ℂ} (hu : u ∈ U) (hn : u ≠ 0) (he : right g u ∈ V) :
    ∀ v ∈ U, right g v ∈ V := by
  let T := U ⊓ V.comap (right g)
  have hs : Stable T := by
    intro a v hv
    refine ⟨h.stable a v hv.1,?_⟩
    change right g (left a v) ∈ V
    rw [← commute]
    exact k a _ hv.2
  have ht : T ≠ ⊥ := T.ne_bot_iff.mpr ⟨u,⟨hu,he⟩,hn⟩
  exact fun _ hx ↦ (h.simple _ inf_le_left hs ht hx).2

/-- A new right translate contributes to the intersection with W,
whereas the preceding sum V has zero intersection. -/
structure Summand (g : H) (U V W : Submodule ℂ (H → ℂ)) : Prop where
  disjoint : Disjoint W V
  meets : ∃ u ∈ U, ∃ w ∈ W, w ≠ 0 ∧ right g u - w ∈ V

namespace Summand
variable {g : H} (s : Summand g U V W) (u : Simple U) (v : Stable V) (w : Stable W)
include s

theorem unique {a f k : H → ℂ} (hf : f ∈ W) (hk : k ∈ W)
    (h₁ : a - f ∈ V) (h₂ : a - k ∈ V) : f = k := by
  apply sub_eq_zero.mp
  apply Submodule.disjoint_def.mp s.disjoint _ (W.sub_mem hf hk)
  simpa only [sub_sub_sub_cancel_left] using V.sub_mem h₂ h₁

include u v

theorem separate {f : H → ℂ} (hf : f ∈ U) (hk : right g f ∈ V) : f = 0 := by
  by_contra hn
  obtain ⟨a,ha,k,hw,ne,he⟩ := s.meets
  have h := u.transfer v g hf hn hk _ ha
  exact ne (s.unique hw (W.zero_mem) he (by rw [sub_zero]; exact h))

include w in
theorem project (f : U) : ∃ k ∈ W, right g f.val - k ∈ V := by
  obtain ⟨a,ha,k,hw,ne,he⟩ := s.meets
  have hn : a ≠ 0 := by
    intro e
    apply ne
    exact s.unique hw W.zero_mem he (by rw [e,map_zero,sub_zero]; exact V.zero_mem)
  have ht : right g a ∈ W ⊔ V :=
    Submodule.mem_sup.mpr ⟨k,hw,_,he,add_sub_cancel _ _⟩
  obtain ⟨y,hy,z,hz,h⟩ := Submodule.mem_sup.mp (u.transfer (w.sup v) g ha hn ht _ f.prop)
  exact ⟨y,hy,by rw [← h,add_sub_cancel_left]; exact hz⟩

end Summand

end BMSZ.Theory.SiegelRegular
