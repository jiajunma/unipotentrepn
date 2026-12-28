import CombUnipotent.Theory.ParabolicTraceFormula
import CombUnipotent.Theory.ParabolicTraceUnitary

/-! # The trace identity and the invariant inner product for a single action -/

noncomputable section

namespace BMSZ.Theory.CharacterSpace.Parabolic
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.Positive
open WavefrontRow.Incidence.Germs
open MeasureTheory Filter Topology
open scoped Classical

variable {M G : Type} [Group M] [Group G]
  [TopologicalSpace M]
  [MeasurableSpace M]
  [TopologicalSpace G]
  [MeasurableSpace G]
  {p : Parabolic M G}

open InducedUnitary
namespace Factors
variable (d : Factors p)
variable [IsTopologicalGroup M] [T2Space M] [BorelSpace M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

variable [d.dm.IsMulRightInvariant] [d.dn.IsMulRightInvariant] (h : d.Scales)
variable {X : Action M} {Y : Action G}

include h in
theorem unitary_trace (v : SmoothPair d.chart X Y)
    (m : MatrixTests p.target)
    (hs : (d.chart.sourceModel X).Valid) (hg : (d.chart.targetModel Y).Valid)
    (a : UnitaryLift.Unitarizable X) :
    UnitaryLift.Unitarizable Y ∧ ∀ f : p.target.test,
      p.target.trace Y f = p.source.trace X (p.constantTerm f) :=
  ⟨d.unitarizable h v.toNormalized a,
    v.regular (fun f ↦ (m.member f).2.continuous)
      (fun f ↦ (m.member f).1) (m.convention d.chart) hs hg⟩

open SmoothInduction
variable {H : Type} [Group H] {Z : Action H}

/-- For a covering Levi, verify descent of the action, with no density
identity or measure comparison left to supply in the section model. -/
def by_descent (S : Sections d.integration Z Y) (e : Z.V ≃L[ℂ] X.V)
    (he : ∀ m n x, e (Z.act (S.levi (d.pair (m,n))) x) = X.act m (e x)) :
    Identifies d X S :=
  ⟨e,d.density_pair h,he⟩

end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
