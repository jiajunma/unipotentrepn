import CombUnipotent.AC.ReesPowers
import CombUnipotent.AC.ReesTorsion

/-! # Power torsion in an axis quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] (f : End R M)

theorem quotient_torsion (I : Submodule R M) (h : I ≤ I.comap f) (x : M) :
    I.mkQ x ∈ torsion (I.mapQ I f h) ↔ x ∈ saturation f I := by
  rw [torsion_iff, saturation_mem f I (fun y hy ↦ h hy)]
  exact exists_congr fun n ↦ by
    rw [power_quotient, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

end BMSZ.AC.Rees
