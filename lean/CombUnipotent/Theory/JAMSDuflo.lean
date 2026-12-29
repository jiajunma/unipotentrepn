import CombUnipotent.Theory.JAMSAdjointIdeal
import CombUnipotent.Theory.JAMSDagger
import CombUnipotent.Theory.JAMSGenerators
import CombUnipotent.Theory.CentralDuflo

/-! # Duflo's full-center assertion in JAMS, page 5 -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family

open UniversalEnvelopingAlgebra AdjointSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The full center of each matrix enveloping algebra, including the
even orthogonal algebra before taking invariants under the outer action. -/
theorem duflo (f : Family) (n : ℕ) : TypeAPacket.Duflo (f.U n) := by
  intro χ
  have hg := generators f n
  have hr := realize_all hg (fun x ↦ generator_realized x)
  exact unique_maximal_of_greatest χ
    (centralIdeal (ι ℂ : f.Lie n →ₗ⁅ℂ⁆ f.U n) dagger χ) centralIdeal_proper
    (centralIdeal_over hg hr) (le_centralIdeal hg hr)

/-- Every proper ideal over the character lies in the unique maximal ideal. -/
theorem le_maximal {f : Family} {n : ℕ} (χ : TypeAPacket.Character (f.U n))
    {I : TwoSidedIdeal (f.U n)} (hi : I ≠ ⊤) (ho : TypeAPacket.Over χ I) :
    I ≤ TypeAPacket.maximal (duflo f n) χ := by
  have hg := generators f n
  have hr := realize_all hg (fun x ↦ generator_realized x)
  have hm := TypeAPacket.maximal_spec (duflo f n) χ
  have h := le_centralIdeal hg hr _ hm.1.1 hm.2
  have e := h.eq_of_not_lt fun hh ↦ centralIdeal_proper (hm.1.2 _ hh)
  rw [e]
  exact le_centralIdeal hg hr I hi ho

end BMSZ.Theory.Paper.JAMS.Family
