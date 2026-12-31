import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import CombUnipotent.Unitary.WittFrame
import CombUnipotent.Unitary.FrameValuePairing
import CombUnipotent.Unitary.FrameValueSigns

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Covariant Matrix
open scoped ComplexConjugate
variable {m : ℕ} {g : GroupLabel} {h k : (Outer m)ˣ} {v w : (Sq g)ˣ} {z : ℂˣ}
variable {A C : Outer m} {B : Sq g}

/-- The enlarged form has two outer sums and the residual form. -/
theorem frame_join (a b c d : OuterVec m) (x y : V g) :
    Q (enlarged m g) (inSignature m g a x b) (inSignature m g c y d) =
      dualValue a c - dualValue b d + Q g x y := by
  rw [frame_pairing a c, frame_pairing b d,
    frame_signs (inSignature m g a x b) (inSignature m g c y d),
    frame_signs x y]
  change
    (∑ i : Fin (m + g.2.1),
        Fin.append a (fun t => x (.inl t)) i *
          conj (Fin.append c (fun t => y (.inl t)) i)) -
      (∑ i : Fin (m + g.2.2),
        Fin.append b (fun t => x (.inr t)) i *
          conj (Fin.append d (fun t => y (.inr t)) i)) = _
  rw [Fin.sum_univ_add (a := m) (b := g.2.1),
    Fin.sum_univ_add (a := m) (b := g.2.2)]
  simp only [Fin.append_left, Fin.append_right]
  ring

end BMSZ.TypeA.Induction.Hermitian
