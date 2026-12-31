import CombUnipotent.Theory.GoodIntegralIsometryRow

/-! # The fixed principal comparison and all registered integrals on one normalized model -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg MeasureTheory
open Analysis.QuotientDual Analysis.Heisenberg.TensorIdentification
open Analysis.CompletedTensor Analysis.StarExact Analysis.RootDensity
open scoped Classical ComplexConjugate

attribute [local instance] CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient QuotientDual.first_quotient Symplectic.Two.model_poly

open scoped InnerProductSpace
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodDifferential GoodParabolic

variable {T : Tower} {C : Charts T} {A : Atlas T} {W : Tensors T}
  {D : LocalData} {L : Stages} {x : ℕ} {xs : DualPart}
  {b : GoodTower.Coordinates C L} {d : Components C A} {c : d.ContinuousNeg}
  {p : Paint (x :: xs)} {hd : 2 ≤ (L.obj p).sig.dim}
  {domain : LiftDomain} (m : GoodParabolic.Chart D W b c p hd domain)
  (a : (L.obj p.tail).toClassicalGroup.CoverData)
  (e : (L.obj p.tail).cycles = lines a (SquareRoot.orbit p.tail))
  (hv : GoodDirections.Full (L.obj p.tail).toClassicalGroup (L.obj p.tail).dirs)
  (hc : GoodGrowth.CompactTopology (L.obj p.tail))

open IntegralChange

variable [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)] (z : (L.obj p).toClassicalGroup.CoverData)
  (ez : (L.obj p).cycles = lines z (SquareRoot.orbit p))
  {D₀ : LocalData} [Fact (LocalData.CharacterActionOn D₀)] [Fact (LocalData.PrimitiveOn D₀)] (r : RegisteredPlan (W.bind C D₀) L)

include e hv hc ez in
theorem normalized_on_plan :
    let t := r.plan.next p
    let q := m.selectedLift (r.plan.rep p.tail)
    let w := chain r.plan p.tail
    Prepared (L.labels p) (L.labels p.tail) hd m.Z.family q w ∧
    Nonempty (Aligned t q w (chain r.plan p) (p.program (L.labels p) (L.labels p.tail) hd)) := by
  have h := along m a e hv hc z ez r (Tensors.on_history r p.tail)
  refine ⟨h,?_⟩
  have ht := Tensors.large r p hd (b.out p) (b.src p)
  obtain ⟨i,hi⟩ := common (t := r.plan.next p) (t' := m.selectedLift (r.plan.rep p.tail))
    ht m.oscillator
  have hm := lift_change hi (r.plan.row p).characters (m.characters _)
  obtain ⟨u,v,hv'⟩ := h.lifted
  obtain ⟨F⟩ := normalize (chain r.plan p) v
    ((r.plan.series p).verified.1.unique (r.plan.result p)) (r.plan.result p).nonzero hi hm
  exact ⟨u,v,F,(same_characters (r.plan.row p).characters (m.characters _)).2,
    fun I ↦ ⟨(r.plan.integral p _).2 I,step r.plan p I⟩,
    fun J ↦ ⟨(hv' J).1,(hv' J).2.1,(hv' J).2.2.1⟩,(hv' h.exists_integral.some).2.2.2⟩

end BMSZ.Theory.GoodIntegral
