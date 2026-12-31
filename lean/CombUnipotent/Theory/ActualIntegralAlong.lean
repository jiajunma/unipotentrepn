import CombUnipotent.Theory.ActualIntegralEquiv

/-! # Every registered step along a fixed parabolic chart -/

noncomputable section

namespace BMSZ.Theory.GoodParabolic
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open GoodDifferential

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}

namespace Chart
open IntegralChange

variable {domain : LiftDomain} (m : Chart D W b c p hd domain)
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
  (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
  (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
  (hc : GoodGrowth.CompactTopology (L.obj p.tail))
  (z : (L.obj p).toClassicalGroup.CoverData)
  (ez : (L.obj p).cycles = lines z (SquareRoot.orbit p))

theorem characters (X : Smooth (L.obj p.tail)) : (m.selectedLift X).Characters p :=
  make_characters _ _ _ m.Z.family _ X m.Z.tests m.same
    (m.action.differential _ (incoming (L.labels p) (L.labels p.tail) hd m.Z.family) X)

variable [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] {D₀ : LocalData} [Fact (LocalData.CharacterActionOn D₀)] [Fact (LocalData.PrimitiveOn D₀)]
  (r : RegisteredPlan (W.bind C D₀) L)

/-- Even when the plan chooses another oscillator realization, both
come from one tensor model and the same source representation. -/
def OnPlan : Prop :=
  let t := r.plan.next p
  let q := m.selectedLift (r.plan.rep p.tail)
  IntegralStep (L.labels p) (L.labels p.tail) hd m.Z.family q ∧
  ∃ i, Intertwines t q i ∧ Matches t q i ∧
    ∀ (v w : Witness (r.plan.rep p.tail)) (I : t.Integral v) (J : q.Integral w),
      IntegralMatches i I J

include e hv hc ez in
theorem on_plan : m.OnPlan r := by
  have out := m.integrals a e hv hc z ez
    (r.plan.rep p.tail) (Tensors.on_history r p.tail)
  have ht := Tensors.large r p hd (b.out p) (b.src p)
  obtain ⟨i,hi⟩ := common (t := r.plan.next p) (t' := m.selectedLift (r.plan.rep p.tail))
    ht m.oscillator
  have hm := lift_change hi (r.plan.row p).characters (m.characters _)
  exact ⟨out,i,hi,hm,fun v w I J ↦
    hm.integral ((r.plan.integral p v).2 I) ((out.identify w).2 J)⟩

end Chart

end BMSZ.Theory.GoodParabolic
