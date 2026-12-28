import CombUnipotent.Theory.SiegelClassification

/-! # Classes and the integral formula on the six good-parity families -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

open GoodIntegral

namespace GoodSiegel.Data

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  {b : Catalog D M} {r : M.Registered D} (m : Data b r)

def SingleHaar (k : Parameter) (t : Labels k.xs k.s k.z) (Y : Action (M.G k.s k.z)) : Prop :=
  ∃ W : Actual (b.position k r) k.orbit t (label k m.parabolic t) Y,
    m.IntegralCycles W.plan ∧ m.parabolic.VerifiedCycles k W

set_option maxHeartbeats 900000 in
theorem single_iff (k : Parameter) (t : Labels k.xs k.s k.z) (Y : Action (M.G k.s k.z)) :
    m.SingleHaar k t Y ↔ Nonempty (Action.Match (M.rep k.s k.z (label k m.parabolic t)) Y) := by
  constructor
  · rintro ⟨W,_⟩
    exact ⟨W.iso⟩
  rintro ⟨i⟩
  obtain ⟨W,h⟩ := m.parabolic.matched_cycles k t i
  exact ⟨W,h.plan.symm ▸ m.integral_cycles,h⟩

set_option maxHeartbeats 1100000 in
theorem classify_single (k : Parameter) (w : b.Wall r k) :
    Classifies (b.Special r k) (m.SingleHaar k) := by
  refine ⟨⟨Equiv.ofBijective _ (m.parabolic.classification k w).1,?_⟩,?_⟩
  · intro t Y h
    rw [m.single_iff]
    exact ⟨fun a ↦ Quotient.exact a,fun a ↦ Quotient.sound a⟩
  rintro t Y ⟨W,_⟩
  exact W.unitary

end GoodSiegel.Data

end BMSZ.Theory
