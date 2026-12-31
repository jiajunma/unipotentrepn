import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame
import CombUnipotent.Unitary.FrameValuePairing
import CombUnipotent.Unitary.FrameValueAddends

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The signed difference pairs opposite Witt coordinates. -/
theorem frame_cross (x y : WittVec m g) :
    dualValue (fun i : Fin m ↦ framePlus (x.1 i) (x.2.2 i)) (fun i : Fin m ↦ framePlus (y.1 i) (y.2.2 i)) -
        dualValue (fun i : Fin m ↦ frameMinus (x.1 i) (x.2.2 i)) (fun i : Fin m ↦ frameMinus (y.1 i) (y.2.2 i)) =
      dualValue x.1 y.2.2 + dualValue x.2.2 y.1 := by
  simp only [frame_pairing]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => frame_addends _ _ _ _

end BMSZ.TypeA.Induction.Hermitian
