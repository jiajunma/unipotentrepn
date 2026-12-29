import CombUnipotent.AC.ReesCommon
import CombUnipotent.AC.OrbitQuotient

/-! # Reading an exact interval in the two common modules
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

open Orbit

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    {D : ModuleCat.{0} A → Prop} {G : Type*} [AddCommGroup G]
    {v : ModuleCat.{0} A → G}

theorem interval_add (h : additive D v) {U V W : Submodule A M}
    (hu : U ≤ V) (hv : V ≤ W) (hW : D (ModuleCat.of A (layer U W))) :
    v (ModuleCat.of A (layer U W)) =
      v (ModuleCat.of A (layer U V)) + v (ModuleCat.of A (layer V W)) := by
  have e := value_quotient h (U.comap W.subtype) (V.comap W.subtype) hW
  rw [sup_eq_right.mpr (Submodule.comap_mono hu)] at e
  obtain ⟨i⟩ := interval_iso (U := U) hv
  exact e.trans (congrArg₂ (· + ·) (iso_value h.1 i.symm) rfl)

theorem interval_reading (s t : End A M) (hd : subquotients D) (hc : common s t D)
    (h : additive D v) :
    additiveOn s t (fun U V ↦ v (ModuleCat.of A (layer U V))) :=
  ⟨fun _ _ _ a hu hv ↦ interval_add h hu hv (origin_member s t hd hc a),
    fun _ _ _ _ _ _ he ↦ iso_value h.1 he.some⟩

end BMSZ.AC.Rees
