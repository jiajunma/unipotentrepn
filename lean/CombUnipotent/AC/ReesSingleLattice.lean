import CombUnipotent.AC.ReesLatticeValue
import CombUnipotent.AC.ReesExactSaturation
import CombUnipotent.AC.ReesLatticeSaturation
import CombUnipotent.AC.OrbitClosedClass

/-! # Independence of the special fibre and additivity before choosing a lattice
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

universe w

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M] (f : End A M) (I : Submodule A M)
    {D : ModuleCat.{0} A → Prop}
    [IsNoetherian A M] (hf : Function.Injective f) (h : ∀ x ∈ I, f x ∈ I)
    (hd : subquotients D)
    (hm : D (ModuleCat.of A (M ⧸ f.range)))
    (hi : D (ModuleCat.of A (I ⧸ (f.restrict (p := I) h).range)))

include hf h hd hm hi in
theorem nested_lattices (hc : ∀ x, ∃ n : ℕ, (f ^ n) x ∈ I) :
    sameClass.{w} D (ModuleCat.of A (M ⧸ f.range))
      (ModuleCat.of A (I ⧸ (f.restrict (p := I) h).range)) := by
  intro G _ v hv
  apply sub_eq_zero.mp
  have e := lattice_difference f I hf h hd hm hi hv
  rw [lattice_saturation f I h hc,sup_top_eq] at e
  obtain ⟨a⟩ := top_layer f.range
  obtain ⟨b⟩ := top_layer (⊤ : Submodule A M)
  rw [e,iso_value hv.1 b]
  have htop := interval_member hd (show f.range ≤ ⊤ from le_top) le_rfl (iso_member hd a hm)
  exact left_eq_add.mp (interval_add hv le_rfl le_rfl htop)

include hf h hd hm hi in
theorem special_additive (hc : ∀ x, f x ∈ I → x ∈ I)
    {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} A → G} (hv : additive D v) :
    v (ModuleCat.of A (M ⧸ f.range)) =
      v (ModuleCat.of A (I ⧸ (f.restrict (p := I) h).range)) +
      v (ModuleCat.of A (M ⧸ (f.range ⊔ I))) := by
  have e := lattice_difference f I hf h hd hm hi hv
  rw [saturation_exact f I h hc] at e
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

end BMSZ.AC.Rees
