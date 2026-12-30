import CombUnipotent.Howe.CentralStable
import CombUnipotent.Theory.JAMSLinearMaximal

/-! # Evaluation at the two actual shifted Verma characters -/

noncomputable section
namespace BMSZ.Theory.CentralTrace
open Paper.JAMS Paper.JAMS.AdjointSpace Paper.JAMS.Family UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
open Counting.Continuation
variable {f : Family} {n : ℕ}

variable {l : List ℤ}

theorem linear_trace_vanishes (hl : l.length = n) (I : TwoSidedIdeal (Family.linear.U n))
    (hI : Over l I) (u : Family.linear.U n) (hu : u ∈ I) : normalized (linearChar n l) u = 0 := by
  have h := TypeAPacket.maximal_spec (duflo Family.linear n) (linearChar n l)
  exact trace_vanishes _ _ h.1.1 h.2 u ((linear_greatest hl).2 hI hu)

theorem classical_trace_vanishes (hc : classicalSize f n) (hl : l.length = n / 2)
    (I : TwoSidedIdeal (f.U n)) (hI : Over l I) (u : f.U n) (hu : u ∈ I) :
    normalized (classicalChar f n l) u = 0 :=
  stable_trace_vanishes (.inr hc) _ I
    ((over_fixed_iff (classicalChar f n l) (classical_kernel_character hc hl) I).mp hI) u hu

theorem classical_radical (hc : classicalSize f n) (hl : l.length = n / 2) :
    IsGreatest {I : TwoSidedIdeal (f.U n) | Over l I}
      (stablePart (radical (classicalChar f n l))) := by
  have e : {I : TwoSidedIdeal (f.U n) | Over l I} =
      {I | OverFixed (classicalChar f n l) I} :=
    Set.ext fun I ↦ over_fixed_iff (classicalChar f n l) (classical_kernel_character hc hl) I
  rw [e]
  exact stable_radical (.inr hc) _

end BMSZ.Theory.CentralTrace
