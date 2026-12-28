import CombUnipotent.Theory.ParabolicTraceBifinite
import CombUnipotent.Theory.ParabolicTraceWindow
import CombUnipotent.Theory.WavefrontColumnExtend
import CombUnipotent.Theory.WavefrontColumnModel

/-! # Arbitrary ordinary tests via compact approximation and regular characters -/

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

open Column

def Chart.sourceModel (c : Chart p) (X : Action M) : CharacterModel :=
  @CharacterModel.mk (@NuclearModel.mk M _ _ c.dm p.source X) _

def Chart.targetModel (c : Chart p) (Y : Action G) : CharacterModel :=
  @CharacterModel.mk (@NuclearModel.mk G _ _ c.dg p.target Y) _

/-- Topology and compact admissibility of a smooth section realization. -/
structure SmoothPair (c : Chart p) (X : Action M) (Y : Action G) extends Normalized c X Y where
  [polyX : PolynormableSpace ℂ X.V]
  [firstX : FirstCountableTopology X.V]
  [polyY : PolynormableSpace ℂ Y.V]
  [firstY : FirstCountableTopology Y.V]
  completeX : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _)
  completeY : @CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _)
  admissible : Admissible p.K Y

variable [IsTopologicalGroup M] [T2Space M] [BorelSpace M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G]

set_option maxHeartbeats 1200000 in
theorem SmoothPair.regular {c : Chart p} {X : Action M} {Y : Action G} (v : SmoothPair c X Y)
    (cont : ∀ f : p.target.test, Continuous f.val)
    (comp : ∀ f : p.target.test, HasCompactSupport f.val)
    (ht : TestConvention c.dk p.target)
    (hs : (c.sourceModel X).Valid) (hg : (c.targetModel Y).Valid)
    (f : p.target.test) :
    p.target.trace Y f = p.source.trace X (p.constantTerm f) := by
  let _ := v.polyX
  let _ := v.polyY
  let _ := v.firstX
  let _ := v.firstY
  have : SeparatingDual ℂ X.V := Analysis.SectionTen.Moment.separating
  let _ := c.compact
  let _ := c.toMeasures.haarK
  let _ := c.toMeasures.right
  let : SecondCountableTopology p.K := inferInstanceAs (SecondCountableTopology (p.K : Set G))
  change Regular c.dm p.source X ∧ FiniteRule c.dm p.source X at hs
  change Regular c.dg p.target Y ∧ FiniteRule c.dg p.target Y at hg
  have bs := c.order_zero (Regular.bound _ _ _ hs.1)
  have bg := Regular.bound _ _ _ hg.1
  apply sub_eq_zero.mp
  apply Column.extend c.dk ht cont comp (bg.sub bs) _ f
  intro a ha
  exact sub_eq_zero.mpr (v.toNormalized.bifinite v.completeX (cont a) (comp a)
    v.completeY v.admissible (ht.1 a) ha hs.2 hg.2)

end BMSZ.Theory.CharacterSpace.Parabolic
