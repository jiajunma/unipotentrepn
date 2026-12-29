import CombUnipotent.AC.ReesLatticeCuts
import CombUnipotent.AC.ReesCommonFromFibre
import CombUnipotent.AC.ReesRestrictedLayer
import CombUnipotent.AC.ReesLatticeDiamond

/-! # The difference of two special fibres for a stable submodule
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M] (f : End A M) (I : Submodule A M)
    {D : ModuleCat.{0} A → Prop}
    [IsNoetherian A M] (hf : Function.Injective f) (h : ∀ x ∈ I, f x ∈ I)
    (hd : subquotients D)
    (hm : D (ModuleCat.of A (M ⧸ f.range)))
    (hi : D (ModuleCat.of A (I ⧸ (f.restrict (p := I) h).range)))

include hf h hd hm hi in
/-- S2 with no flatness hypothesis on the quotient. Both given fibres
belong to the domain of the reading. The third term removes precisely
the power torsion in the quotient before specializing. -/
theorem lattice_difference {G : Type*} [AddCommGroup G] {v : ModuleCat.{0} A → G}
    (hv : additive D v) :
    v (ModuleCat.of A (M ⧸ f.range)) -
      v (ModuleCat.of A (I ⧸ (f.restrict (p := I) h).range)) =
      v (ModuleCat.of A (M ⧸ (f.range ⊔ saturation f I))) := by
  obtain ⟨m⟩ := top_layer f.range
  obtain ⟨i⟩ := layer_restriction f I h
  obtain ⟨z⟩ := top_layer (f.range ⊔ saturation f I)
  obtain ⟨e⟩ := layer_diamond f I
  have hm' := iso_member hd m hm
  have hi' := iso_member hd i hi
  have hfi : I.map f ≤ f.range ⊓ I := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,h x hx⟩
  have a := interval_add hv (show f.range ≤ f.range ⊔ I from le_sup_left) le_top hm'
  have b := interval_add hv hfi inf_le_right hi'
  have c := lattice_endpoint f I hf h hd hv hm' hi'
  rw [iso_value hv.1 m,iso_value hv.1 i,iso_value hv.1 z,a,b,iso_value hv.1 e,c]
  abel

end BMSZ.AC.Rees
