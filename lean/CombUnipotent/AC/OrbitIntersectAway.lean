import CombUnipotent.AC.OrbitSubquotients
import CombUnipotent.AC.OrbitElementary

/-! # Forget the ambient bound on a kernel and cokernel
-/

noncomputable section
namespace BMSZ.AC.Orbit
open Module
open scoped Classical

variable {R : Type} [Ring R] {D S : ModuleCat.{0} R → Prop}

theorem intersection_away {U Y : ModuleCat.{0} R} (f : U →ₗ[R] Y)
    (hf : away (fun X ↦ D X ∧ S X) f) :
  away S f := by
  exact ⟨hf.1.2, hf.2.2⟩

end BMSZ.AC.Orbit
