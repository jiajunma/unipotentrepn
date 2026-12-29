import CombUnipotent.AC.ReesLayerExtension
import CombUnipotent.AC.ReesInterchange
import CombUnipotent.AC.ReesKilledCommon

/-! # Recovering the intersection bound by the opposite filtration
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Orbit

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    {D S : ModuleCat.{0} A → Prop}
    (s t : End A M)

theorem recover_layers (h : Commute s t) (hi : Function.Injective s)
    (hd : subquotients D) (hs : subquotients S) (he : extensionsIn D S)
    (hk : D (ModuleCat.of A (layer (s * t).range (s.range ⊓ t.range))))
    (hc : S (ModuleCat.of A (layer (s.range ⊔ t.range) ⊤))) (n : ℕ)
    (hn : S (ModuleCat.of A (layer (s * t).range (down s t.range n)))) :
    S (ModuleCat.of A (layer (s * t).range (s.range ⊓ t.range))) := by
  have hv := range_stable s t h
  induction n with
  | zero => rwa [down_zero _ _ hv] at hn
  | succ n ih =>
    apply ih
    have h₂ := down_anti s t.range (Nat.le_succ n)
    have hl : (s * t).range ≤ down s t.range (n+1) := by
      rw [← range_product]
      exact le_sup_left
    have hu : s.range ⊔ t.range ≤ up s t.range n := by
      rw [← up_zero s t.range]
      exact up_mono s t.range hv (Nat.zero_le n)
    have hw : down s t.range n ≤ s.range ⊓ t.range := by
      rw [← down_zero s t.range hv]
      exact down_anti s t.range (Nat.zero_le n)
    refine layer_extension hs he hl h₂ (interval_member hd le_rfl hw hk) hn ?_
    obtain ⟨e⟩ := piece s t.range hi hv n
    exact iso_member hs e (interval_member hs hu le_top hc)

theorem recover_correction [IsNoetherian A M] (h : Commute s t)
    (hi : Function.Injective s) (hd : subquotients D) (hs : subquotients S)
    (he : extensionsIn D S) (hz : ∀ X : ModuleCat.{0} A, D X → Subsingleton X → S X)
    (hk : D (ModuleCat.of A (layer (s * t).range (s.range ⊓ t.range))))
    (hc : S (ModuleCat.of A (layer (s.range ⊔ t.range) ⊤))) :
    common s t S := by
  obtain ⟨n,_,e⟩ := cuts_end s t.range (range_stable s t h)
  refine ⟨hc,recover_layers s t h hi hd hs he hk hc n ?_⟩
  rw [e,range_product]
  have hsub : (s * t).range ≤ s.range ⊓ t.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨t x,rfl⟩,range_stable s t h _ ⟨x,rfl⟩⟩
  exact hz _ (interval_member hd le_rfl hsub hk) (trivial_layer _)

end BMSZ.AC.Rees
