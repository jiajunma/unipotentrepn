import CombUnipotent.Howe.HilbertTransfer

/-!
# Two Hilbert models with the same local hypotheses

A continuous translation bound, its local estimate on each one-parameter
subgroup and compact isometry suffice. The source and its dual may use
different global bounds.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.OpenCell.Closure Filter Topology RallisRange.SourceNorms
open Analysis.StarExact.Decay Theory.GoodSobolev
open Theta Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate

variable {S : ClassicalGroup} {d : S.CoverData}
  {E Q : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {π : S.G →* (E →L[ℂ] E)} {j : E →L[ℂ] Q}
  {U : S.G →* (Q →L[ℂ] Q)}

structure Model (d : S.CoverData) (π : S.G →* (E →L[ℂ] E)) (j : E →L[ℂ] Q)
    (U : S.G →* (Q →L[ℂ] Q)) : Prop where
  smooth : CasselmanWallach d π
  injective : Function.Injective j
  dense : DenseRange j
  extension : Extends π j U
  controlled : ∃ r : Scale.Controlled π, r.p = normA j
  growth : LocalGrowth d π (normA j)
  compact : ∀ (k : S.native.K) x, normA j (π k.val x) = normA j x

variable (a : CasselmanWallach d π) (hi : Function.Injective j) (hd : DenseRange j)
  (hc : ExactCost π (normA j))

include a hi in
theorem original : Model d π j (action hd hc) :=
  ⟨a,hi,hd,extends_action hd hc,hc.controlled j.continuous.norm,local_of_exact d hc,hc.isometry⟩

attribute [local instance] dualHilbert
open Prescribed

variable {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  {σ : S.G →* (V →L[ℂ] V)} {B : Pairing E V} (b : Contragredient d π σ B)

theorem second : Model d σ (linearDual (dual b hi hd hc)) (transpose (action hd hc)) :=
  ⟨b.right,linearDual_injective b hi hd hc,linearDual_dense b hi hd hc,
    linearDual_extends b hi hd hc,linearDual_cost b hi hd hc,
    linearDual_growth b hi hd hc,linearDual_compact b hi hd hc⟩

namespace Model

variable (m : Model d π j U)

include m
omit [CompleteSpace Q]

theorem joint : Continuous (fun u : S.G × Q ↦ U u.1 u.2) := by
  obtain ⟨r,hr⟩ := m.controlled
  exact Extends.joint m.dense m.extension m.smooth.strong r hr

theorem separates (x : E) (h : normA j x = 0) : x = 0 :=
  m.injective ((norm_eq_zero.mp (show ‖j x‖ = 0 from h)).trans (map_zero _).symm)

theorem isometric (k : S.native.K) (x y : Q) : ⟪U k.val x,U k.val y⟫_ℂ = ⟪x,y⟫_ℂ :=
  Extends.inner m.dense m.extension k.val (m.compact k) x y

theorem skew (A : CartanAxes S.space S.sig) (w : WeakAction (S := S) π) :
    Skew j (Sobolev.generator d A w) := by
  intro i
  refine Theory.GoodSobolev.skew j (p := fun t ↦ π (CompactJet.axes d A i t)) ?_ ?_ ?_
    (CompactJet.axis_delta A w m.smooth i)
  · intro t x y
    rw [← m.extension,← m.extension]
    exact m.isometric (compactLine d A i t) _ _
  · exact fun x ↦ (m.smooth.strong x).comp (CompactJet.axes_direction d A i).cont
  intro x
  rw [(CompactJet.axes_direction d A i).zero,map_one]
  rfl

end Model
end BMSZ.Howe.HilbertOrbit
