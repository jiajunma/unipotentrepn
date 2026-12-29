import CombUnipotent.AC.ReesPiece
import CombUnipotent.AC.ReesAdditive

/-! # Torsion cancellation for a stable submodule with arbitrary quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M] (f : End A M) (I : Submodule A M)
    {D : ModuleCat.{0} A → Prop} {G : Type*} [AddCommGroup G]
    {v : ModuleCat.{0} A → G}
    (hf : Function.Injective f) (h : ∀ x ∈ I, f x ∈ I)
    (hd : subquotients D) (hv : additive D v)
    (hm : D (ModuleCat.of A (layer f.range ⊤)))
    (hi : D (ModuleCat.of A (layer (I.map f) I)))

include hf h hd hv hm hi in
theorem lattice_cuts (n : ℕ) :
    v (ModuleCat.of A (layer (up f I n) ⊤)) -
      v (ModuleCat.of A (layer (I.map f) (down f I n))) =
    v (ModuleCat.of A (layer (f.range ⊔ I) ⊤)) -
      v (ModuleCat.of A (layer (I.map f) (f.range ⊓ I))) := by
  induction n with
  | zero => rw [up_zero,down_zero _ _ h]
  | succ n ih =>
    have u := up_mono f I h (Nat.le_succ n)
    have d := down_anti f I (Nat.le_succ n)
    have hl : I.map f ≤ down f I (n+1) := le_sup_left
    have hu : f.range ≤ up f I n := le_sup_left
    have hu' : down f I n ≤ I := by
      apply le_trans (down_anti f I (Nat.zero_le n))
      rw [down_zero _ _ h]
      exact inf_le_right
    obtain ⟨e⟩ := piece f I hf h n
    have a := interval_add hv u le_top (interval_member hd hu le_top hm)
    have b := interval_add hv hl d (interval_member hd le_rfl hu' hi)
    rw [← ih,a,b,iso_value hv.1 e]
    abel

include hf h hd hv hm hi in
theorem lattice_endpoint [IsNoetherian A M] :
    v (ModuleCat.of A (layer (f.range ⊔ saturation f I) ⊤)) =
    v (ModuleCat.of A (layer (f.range ⊔ I) ⊤)) -
      v (ModuleCat.of A (layer (I.map f) (f.range ⊓ I))) := by
  obtain ⟨n,hu,hl⟩ := cuts_end f I h
  have hz : v (ModuleCat.of A (layer (I.map f) (I.map f))) = 0 := by
    have hi' : I.map f ≤ I := by
      rintro _ ⟨x,hx,rfl⟩
      exact h _ hx
    exact left_eq_add.mp (interval_add hv le_rfl le_rfl
      (interval_member hd le_rfl hi' hi))
  have e := lattice_cuts f I hf h hd hv hm hi n
  rw [hu,hl,hz,sub_zero] at e
  exact e

end BMSZ.AC.Rees
