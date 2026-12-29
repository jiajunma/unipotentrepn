import CombUnipotent.Annihilator.LayerPullback
import CombUnipotent.Annihilator.LayerPullTail
import CombUnipotent.Annihilator.CompositionPermutation

/-! # A submodule takes a submultiset of the composition factors
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Composition
open Module Wall
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R] {L M N : Fibre R} {U V : Submodule ℂ M.V}
    (f : L.V →ₗ[ℂ] M.V) (hf : ∀ a v, f (L.d a v) = M.d a (f v))
variable {I : Type} {A : I → Fibre R} {l m : List I}

include hf in
theorem pull_series (hi : Function.Injective f) (hs : ∀ i, (A i).Simple)
    (s : Series M A V l) :
    ∃ t m, Series L A (V.comap f) m ∧ l.Perm (t ++ m) := by
  induction s with
  | nil =>
    rw [Submodule.comap_bot, LinearMap.ker_eq_bot.mpr hi]
    exact ⟨[], [], .nil, .nil⟩
  | @add U V l i _ hu g ih =>
    obtain ⟨t,m,hm,ht⟩ := ih
    have hle : U.comap f ≤ V.comap f := Submodule.comap_mono hu
    by_cases hn : V.comap f ≤ U.comap f
    · exact ⟨t ++ [i],m,by rwa [le_antisymm hn hle],subrow_layer ht i⟩
    · exact ⟨t,m ++ [i],.add hm hle (pull_factor f hf g (hs i) hn),
        by simpa only [List.append_assoc] using ht.append_right [i]⟩

include hf in
theorem factors_of_injection (hi : Function.Injective f) (hs : ∀ i, (A i).Simple)
    (hd : ∀ i j, Equivalent (A i) (A j) → i = j)
    (s : Series M A ⊤ l) (u : Series L A ⊤ m) :
    ∃ t, l.Perm (t ++ m) := by
  obtain ⟨t,p,hp,ht⟩ := pull_series f hf hi hs s
  rw [Submodule.comap_top] at hp
  exact ⟨t, ht.trans ((perm hs hd hp u).append_left t)⟩

end BMSZ.Counting.Continuation.AV.Composition
