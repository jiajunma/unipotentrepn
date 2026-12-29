import CombUnipotent.Howe.StepComparison

/-!
# Criteria for agreement of a full row with its integral quotient

Whenever the integral quotient is simple, the kernel test detects
simplicity of the full row. For a simple predecessor and a nonzero
positive integral quotient it also detects unitarizability.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical

open Analysis (Kind Pairing CompletedTensor Model)
open Analysis.QuotientDual Theory.WavefrontRow.Incidence UnitaryLift
open Analysis.Positive Analysis.Symplectic Analysis.RootDensity Orbit
open Analysis.Positive.ClassicalRoots
open Construction RowCharacters


open MeasureTheory Analysis Analysis.Heisenberg Analysis.SectionTen
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  CompletedTensor.first_countable QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_t2 StarExact.full_smul

variable (P : Choices) {x : ℕ} {xs : DualPart} (p : Paint (x :: xs))
  {Q : SchrödingerPair (TargetGroup p) (SourceGroup p)}
  {X : Action (SourceGroup p).G} {m : Measure (SourceGroup p).G} [m.IsHaarMeasure]
  (D : StepData p Q X m)
  [PolynormableSpace ℂ X.V] (a : CasselmanWallach Q.source (operators X))
  (e : row P p.tail = tag p.kind.dual p.tail.sign (label X))
include a e

theorem rowToIntegral_quotient :
    (row_rep P p).Quotient (afterIntegral p D) :=
  ⟨rowToIntegral P p D a e,rowToIntegral_equivariant P p D a e,
    rowToIntegral_onto P p D a e,rowToIntegral_open P p D a e⟩

def rowIdentification (h : Function.Injective D.projection) :
    Action.Match (row_rep P p) (afterIntegral p D) :=
  ⟨rowToIntegral P p D a e,rowToIntegral_equivariant P p D a e,
    (Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
      ⟨(rowToIntegral P p D a e).continuous,(rowToIntegral_injective P p D a e).mpr h,
        rowToIntegral_open P p D a e⟩).isEmbedding,rowToIntegral_onto P p D a e⟩

theorem row_simple_iff (s : (afterIntegral p D).Simple) :
    (row_rep P p).Simple ↔ Function.Injective D.projection := by
  refine ⟨fun t ↦ (rowToIntegral_injective P p D a e).mp ?_,fun h ↦
    TypeAPacket.matched_simple (TypeAPacket.inverse (rowIdentification P p D a e h)) s⟩
  exact onto_injective t (rowToIntegral_equivariant P p D a e) (rowToIntegral_onto P p D a e) s.1

theorem same_iff (s : (afterIntegral p D).Simple) :
    Nonempty (Action.Match (row_rep P p) (afterIntegral p D)) ↔ Function.Injective D.projection :=
  ⟨fun ⟨m⟩ ↦ (row_simple_iff P p D a e s).mp
    (TypeAPacket.matched_simple (TypeAPacket.inverse m) s),fun h ↦ ⟨rowIdentification P p D a e h⟩⟩

theorem row_unitary_iff (b : (row_rep P p.tail).Simple) (u : Unitarizable (afterIntegral p D))
    (n : Nontrivial (afterIntegral p D).V) :
    Unitarizable (row_rep P p) ↔ Function.Injective D.projection := by
  have q := rowToIntegral_quotient P p D a e
  have s := row_positive P p b q u n
  exact ⟨fun v ↦ (row_simple_iff P p D a e s).mp
    (simple_of_positive P p b v (quotient_nonzero q s)),
    fun h ↦ unitary_pull (rowIdentification P p D a e h) u⟩

end BMSZ.Howe.SmoothTower
