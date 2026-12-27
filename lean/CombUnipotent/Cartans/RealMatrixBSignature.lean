import CombUnipotent.Cartans.RealMatrixOrthogonal
import CombUnipotent.Cartans.RealFrameBPacket
import CombUnipotent.Cartans.EvenLabels

/-! # The signatures of the actual type B and D matrix Cartans -/

noncomputable section

namespace BMSZ.Counting
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Orbit
namespace CartanB.Langlands
variable {p q n : ℕ} (x : Cartan p q)

abbrev standard := RealMatrix.odd x.t (compact p q x).s (compact p q x).r (Fin x.a) (positive x)

theorem standard_signature (h : p + q = 2*n + 1) :
    (standard x).space.gradingSignature = (p,q) := by
  rw [standard,RealMatrix.odd_signature,Fintype.card_fin]
  have hp := x.pos
  have hq := x.neg
  change (2*x.t + x.a + 2 * ((p - (2*x.t+x.a))/2) + (if positive x then 1 else 0),
      2*x.t + x.a + 2 * ((q - (2*x.t+x.a))/2) + (if positive x then 0 else 1)) = (p,q)
  simp only [positive,beq_iff_eq]
  split <;> exact Prod.ext (by dsimp; omega) (by dsimp; omega)

variable {xs : DualPart}

theorem signature (h : DualOrbit xs (root .B)) (hz : Form xs .B (p,q)) :
    (standard x).space.gradingSignature = (p,q) :=
  standard_signature x (total_rank h hz)

end CartanB.Langlands

namespace CartanD
variable {b g p q : ℕ}

theorem signature (x : Label b g p q) :
    (RealMatrix.paired (x.t+x.u) x.s x.r (Fin (x.c+x.d+x.l))).space.gradingSignature = (p,q) := by
  rw [RealMatrix.paired_signature,Fintype.card_fin,x.pos,x.neg]

end CartanD

end BMSZ.Counting
