import CombUnipotent.AC.ReesSpecialRange
import CombUnipotent.AC.ReesSpecialRangeIso
import CombUnipotent.AC.ReesSingleLattice

/-! # Power-clearing embeddings give the same special class
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

universe w

variable {A M N : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : End A M) (g : End A N) (i : M →ₗ[A] N) (h : ∀ x, i (f x) = g (i x))
    {D : ModuleCat.{0} A → Prop}

include h in
theorem clearing_class [IsNoetherian A N] (hi : Function.Injective i)
    (hg : Function.Injective g) (hc : ∀ y, ∃ n : ℕ, (g ^ n) y ∈ i.range)
    (hd : subquotients D)
    (hm : D (ModuleCat.of A (M ⧸ f.range))) (hn : D (ModuleCat.of A (N ⧸ g.range))) :
    sameClass.{w} D (ModuleCat.of A (M ⧸ f.range)) (ModuleCat.of A (N ⧸ g.range)) := by
  have hs := special_range f g i h
  obtain ⟨a⟩ := special_range_iso f g i h hi
  obtain ⟨b⟩ := layer_restriction g i.range hs
  have e := a.trans b.symm
  have hc' := nested_lattices.{w} g i.range hg hs hd hn (iso_member hd e hm) hc
  intro G _ v hv
  exact (iso_value hv.1 e).trans (hc' G v hv).symm

end BMSZ.AC.Rees
