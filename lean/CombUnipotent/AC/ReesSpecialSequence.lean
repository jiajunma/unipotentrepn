import CombUnipotent.AC.ReesSpecialRangeIso
import CombUnipotent.AC.ReesSpecialQuotientIso
import CombUnipotent.AC.ReesSpecialKernel
import CombUnipotent.AC.ReesSpecialPreimage
import CombUnipotent.AC.ReesSingleLattice

/-! # Specializing all three terms of an equivariant short exact sequence
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

variable {A M N : Type} [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (f : End A M) (g : End A N) (i : M →ₗ[A] N) (h : ∀ x, i (f x) = g (i x))
    {D : ModuleCat.{0} A → Prop}

include h in
theorem specialization_additive [IsNoetherian A N]
    {P : Type} [AddCommGroup P] [Module A P] (t : End A P) (q : N →ₗ[A] P)
    (hq : ∀ x, q (g x) = t (q x)) (hi : Function.Injective i) (hp : Function.Surjective q)
    (hex : i.range = q.ker) (hg : Function.Injective g) (ht : Function.Injective t)
    (hd : subquotients D) (hm : D (ModuleCat.of A (M ⧸ f.range)))
    (hn : D (ModuleCat.of A (N ⧸ g.range)))
    {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} A → G} (hv : additive D v) :
    v (ModuleCat.of A (N ⧸ g.range)) =
      v (ModuleCat.of A (M ⧸ f.range)) + v (ModuleCat.of A (P ⧸ t.range)) := by
  have hk := special_kernel g t q hq
  have hc := special_preimage g t q hq ht
  have ha := special_range_iso f g i h hi
  rw [hex] at ha
  obtain ⟨a⟩ := ha
  obtain ⟨b⟩ := layer_restriction g q.ker hk
  obtain ⟨c⟩ := special_surj_iso g t q hq hp
  have e := a.trans b.symm
  rw [special_additive g q.ker hg hk hd hn (iso_member hd e hm) hc hv,
    iso_value hv.1 e,iso_value hv.1 c]

end BMSZ.AC.Rees
