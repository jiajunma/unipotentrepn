import CombUnipotent.AC.ReesIntervalImage
import CombUnipotent.AC.ReesIntervalProjection

/-! # The two classes of modules needed at the common origin
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Orbit

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    {D : ModuleCat.{0} A → Prop}

theorem interval_member (hd : subquotients D) {I U V J : Submodule A M}
    (hi : I ≤ U) (hj : V ≤ J) (h : D (ModuleCat.of A (layer I J))) :
    D (ModuleCat.of A (layer U V)) := by
  obtain ⟨f,hf⟩ := interval_surj (W := J) hi
  have q := surjective_member hd f hf h
  obtain ⟨e⟩ := interval_iso (U := U) hj
  exact iso_member hd e.symm (sub_member hd q _)

variable (s t : End A M)

/-- Both the common unsaturated fibre and the intersection term belong to
the chosen class of modules. No support condition on the full family is used. -/
def common (D : ModuleCat.{0} A → Prop) : Prop :=
  D (ModuleCat.of A (layer (s.range ⊔ t.range) ⊤)) ∧
    D (ModuleCat.of A (layer (s * t).range (s.range ⊓ t.range)))

theorem origin_member (hd : subquotients D) (hc : common s t D)
    {U V : Submodule A M} (h : atOrigin s t U V) :
    D (ModuleCat.of A (layer U V)) := by
  rcases h.2 with hu | ⟨hu,hv⟩
  · exact interval_member hd hu le_top hc.1
  exact interval_member hd hu hv hc.2

end BMSZ.AC.Rees
