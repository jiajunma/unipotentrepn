import CombUnipotent.Howe.CenterSingleton
import CombUnipotent.Howe.CenterQuotient

/-!
# Agreeing with a nonzero integral quotient at a singleton bound

Test the final integral action only for nonvanishing. When its full
smooth source has a singleton upper bound, detection alone implies
that each projection with that nonzero target is an isomorphism.
-/

noncomputable section
namespace BMSZ.Theory.Paper.Howe
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Howe.SmoothTower InducedUnitary
open Analysis.Positive Analysis.Symplectic Analysis.StarExact _root_.ILS
open scoped Classical
open Theory.GoodTower Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.RootDensity Analysis.Heisenberg MeasureTheory
open Analysis.Positive.ClassicalRoots Construction RowCharacters
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul
open Heisenberg.TensorIdentification Orbit

open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer
open Analysis.OpenCell.Compact Analysis.Polar.Lie
open scoped ComplexConjugate

open Orbit.MYD _root_.ACResult

variable {ys : DualPart} (p : Paint ys) (P : Choices)
  (u : ∃ E, p.cycle = MYD.generator E)
  (d : ∀ M, Visible (X := row_rep P p) (paintCycles p) M)
include u d

theorem singleton_full (n : Nontrivial (row_rep P p).V) :
    (row_rep P p).Simple ∧ (paintCycles p).has (operators (row_rep P p)) p.cycle := by
  obtain ⟨v,h,le⟩ := full_upper P p
  obtain ⟨E,e⟩ := u
  rw [e] at le ⊢
  exact singleton_simple (row_smooth P p).chains.1 h le d n

theorem singleton_projection {Y : Action (groupAt p.kind p.sign).G}
    (f : (row_rep P p).V →L[ℂ] Y.V)
    (e : (row_rep P p).Intertwines Y f) (ho : IsOpenMap f) (hs : Function.Surjective f)
    (n : Nontrivial Y.V) :
    ∃ i : Action.Match (row_rep P p) Y, i.f = f ∧
      (paintCycles p).has (operators Y) p.cycle := by
  obtain ⟨s,h⟩ := singleton_full p P u d hs.nontrivial
  let i : Action.Match (row_rep P p) Y :=
    ⟨f,e,(Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨f.continuous,onto_injective s e hs n,ho⟩).isEmbedding,hs⟩
  exact ⟨i,rfl,match_reading (paintCycles p) i h⟩

theorem singleton_integral {i : Index} (a : Iterates p i) (n : Nontrivial (repAt p i).V) :
    row P p = i ∧ (row_rep P p).Simple ∧ Unitarizable (row_rep P p) ∧
    Genuine (groupAt p.kind p.sign).native.defining (operators (row_rep P p)) ∧
    HasOrder (atCover p) (row_rep P p) (order p) ∧
    (paintCycles p).has (operators (row_rep P p)) p.cycle ∧
    (paintCycles p).has (operators (repAt p i)) p.cycle := by
  obtain ⟨f,hf,hs,ho⟩ := a.quotient P
  obtain ⟨l,_,c⟩ := singleton_projection p P u d f hf ho hs n
  exact ⟨(a.agrees_iff P).mpr ⟨l⟩,(simple_match l).mpr (a.simple_iff.mpr n),unitary_pull l a.unitary,
    row_genuine P p,HasOrder.pull l a.bound,(match_cycle_iff _ l).mpr c,c⟩

end BMSZ.Theory.Paper.Howe
