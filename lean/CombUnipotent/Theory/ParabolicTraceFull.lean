import CombUnipotent.Theory.ParabolicTraceRegular
import CombUnipotent.Theory.ParabolicTraceSections

/-! # The very same sections act in the invariant form and in the trace -/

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

open InducedUnitary SmoothInduction
namespace Factors
variable {d : Factors p}
variable [IsTopologicalGroup M] [T2Space M] [BorelSpace M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
variable {H : Type} [Group H] {A : Decomposition d.P d.dk} {X : Action M} {Z : Action H}
  {Y : Action G} {S : Sections A Z Y}
namespace Identifies
variable (h : Identifies d X S)

/-- Every smooth covariant function is realized by the given action.
The chosen map is evaluation on exactly the original section. -/
def normalized (hs : SmoothInduction.Full S {a | Direction a})
    (ho : ∀ x, Continuous fun m ↦ X.act m x) : Parabolic.Normalized d.chart X Y where
  W := d.rho X
  strong := d.rho_strong X ho
  weighted := d.rho_pair X
  orbit := ho
  ev := h.eval
  right g a y := by
    simp only [h.eval_apply,S.translate]
  cov a g y := by
    change h.e (S.realize y (_ * g)) = d.rho X a (h.e (S.realize y g))
    rw [SmoothInduction.covariance S a]
    exact h.transport a _
  joint := h.e.continuous.comp ((S.realize.continuous.comp continuous_fst).eval continuous_snd)
  detects y hy := by
    apply S.separates y
    intro k
    apply h.e.injective
    rw [map_zero]
    exact hy k.val
  full φ hφ hsm := by
    have hm : SmoothInduction.Smooth {a | Direction a} φ := hsm
    obtain ⟨y,hy⟩ := hs.onto _ (hm.comp h.e.symm.toContinuousLinearMap)
      (h.pull_section hφ)
    exact ⟨y,fun g ↦ by rw [eval_apply,hy]; exact h.e.apply_symm_apply _⟩

def smoothPair (hs : SmoothInduction.Full S {a | Direction a}) (ho : ∀ x, Continuous fun m ↦ X.act m x)
    (hc : CompleteModel X) [PolynormableSpace ℂ X.V] [PolynormableSpace ℂ Y.V]
    (ha : Column.Admissible p.K Y) : SmoothPair d.chart X Y where
  toNormalized := h.normalized hs ho
  firstX := hc.count
  firstY := hs.complete.count
  completeX := hc.complete
  completeY := hs.complete.complete
  admissible := ha

end Identifies
end Factors

end BMSZ.Theory.CharacterSpace.Parabolic
