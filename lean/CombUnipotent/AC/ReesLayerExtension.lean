import CombUnipotent.AC.OrbitExtension
import CombUnipotent.AC.ReesCommon

/-! # Gluing adjacent layers in the prescribed subcategory
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Orbit

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    {D S : ModuleCat.{0} A → Prop}

theorem layer_extension (hs : subquotients S) (he : extensionsIn D S)
    {U V W : Submodule A M} (hu : U ≤ V) (hv : V ≤ W)
    (h : D (ModuleCat.of A (layer U W)))
    (a : S (ModuleCat.of A (layer U V))) (b : S (ModuleCat.of A (layer V W))) :
    S (ModuleCat.of A (layer U W)) := by
  obtain ⟨i⟩ := interval_iso (U := U) hv
  apply above_quotient hs he _ _ h (iso_member hs i a)
  rwa [sup_eq_right.mpr (Submodule.comap_mono hu)]

theorem trivial_layer (U : Submodule A M) : Subsingleton (layer U U) := by
  refine subsingleton_of_forall_eq 0 ?_
  intro x
  obtain ⟨y,rfl⟩ := (U.comap U.subtype).mkQ_surjective x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact y.prop

end BMSZ.AC.Rees
