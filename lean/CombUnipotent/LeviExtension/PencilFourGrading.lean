import CombUnipotent.LeviExtension.PencilDyadGrading
import CombUnipotent.LeviExtension.PencilDyadNegative
import CombUnipotent.LeviExtension.PencilDyad
import CombUnipotent.LeviExtension.PencilFourSlope
import CombUnipotent.LeviExtension.PencilFourTail

/-! # The pencil identity follows from the involution and sign identities -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- The pencil identity follows from the involution and sign identities. -/
theorem pencil_four_grading (hd : Q.d = -1) (ht : T ∈ Q.p) (hs : Q.S u = v) :
    ∀ x : V, Q.S (pencilDyad Q u (T v) x) = pencilDyad Q v (T u) (Q.S x) := by
  intro x
  have hSv : Q.S v = u := by
    rw [← hs, Q.S_sq]
  have hTv : Q.S (T v) = -T u := by
    rw [ht.2 v, hSv]
  rw [pencil_dyad_grading T u (T v) hd x, hs, hTv,
    pencil_dyad_negative T v (T u)]
  simp

end BMSZ.Theory.LeviExtension.Effective
