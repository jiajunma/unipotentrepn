import CombUnipotent.Howe.HilbertCompact

/-!
# The full mixed derivative graph

Every derivative of every order exists in the given Hilbert norm.
Projecting this graph onto just the compact coordinates already
recovers the original topology, even when the group is noncompact.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit.Model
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
  (m : Model d π j U) (A : CartanAxes S.space S.sig) (w : WeakAction (S := S) π)

open CompactJet

include m

theorem real_derivatives (p : Lines S) (l : List (Lines S)) (x : E) (s : ℝ) :
    HasDerivAt (fun t ↦ U (p.val t) (jet j (derivative m.smooth) x l))
      (U (p.val s) (jet j (derivative m.smooth) x (p :: l))) s :=
  m.direction p.property (operator_exists m.smooth p).choose_spec _ s

theorem mixed_real (x : E) : Mixed U allLines (jet j (derivative m.smooth) x) :=
  fun p l ↦ m.direction_zero p.property (operator_exists m.smooth p).choose_spec
    (op (derivative m.smooth) l x)

theorem all_iff (y : Q) : SmoothVector U allLines y ↔ y ∈ Set.range j := by
  constructor
  · intro hy
    let A := (CartanAxes.exists_axes S.space S.sig).some
    exact (m.vector_iff A y).mp
      (hy.reindex U allLines (fun i ↦ (⟨axes d A i,axes_direction d A i⟩ : Lines S)))
  rintro ⟨x,rfl⟩
  exact ⟨_,m.mixed_real x,rfl⟩

theorem compact_iff_all (y : Q) :
    SmoothVector U (axes d A) y ↔ SmoothVector U allLines y :=
  (m.vector_iff A y).trans (m.all_iff y).symm

theorem real_unique {z : List (Lines S) → Q} (hz : Mixed U allLines z) :
    ∃! x, jet j (derivative m.smooth) x = z := by
  obtain ⟨x,hx⟩ := (m.all_iff (z [])).mp ⟨z,hz,rfl⟩
  refine ⟨x,Mixed.unique _ _ (m.mixed_real x) hz hx,fun y hy ↦ m.injective ?_⟩
  exact (congrFun hy []).trans hx.symm

theorem restrict_real (x : E) :
    (jet j (derivative m.smooth) x) ∘
      List.map (fun i ↦ (⟨axes d A i,axes_direction d A i⟩ : Lines S)) =
      jet j (Sobolev.generator d A w) x := by
  apply Mixed.unique U (axes d A)
  · intro i l
    exact m.mixed_real x ⟨axes d A i,axes_direction d A i⟩
      (l.map fun k ↦ ⟨axes d A k,axes_direction d A k⟩)
  · exact (m.mixed_iff A w).mpr (jet_mem _ _ (m.skew A w) x)
  rfl

theorem real_embedding :
    Topology.IsClosedEmbedding (jet j (derivative m.smooth)) := by
  let A := (CartanAxes.exists_axes S.space S.sig).some
  let w := m.smooth.toSmoothModerate.weakAction
  let f (i) : Lines S := ⟨axes d A i,axes_direction d A i⟩
  let r (z : List (Lines S) → Q) := z ∘ List.map f
  have h : Topology.IsInducing (jet j (derivative m.smooth)) := by
    apply Topology.IsInducing.of_comp (g := r) (jet j (derivative m.smooth)).continuous
      (continuous_pi fun l ↦ continuous_apply (l.map f))
    have he : r ∘ jet j (derivative m.smooth) = jet j (Sobolev.generator d A w) :=
      funext (m.restrict_real A w)
    rw [he]
    exact m.inducing A w
  have hc := m.smooth.complete
  rw [IsUniformAddGroup.rightUniformSpace_eq] at hc
  exact ⟨⟨h,fun _ _ e ↦ m.injective (congrFun e [])⟩,
    (AddMonoidHom.isUniformInducing_of_isInducing h).isComplete_range.isClosed⟩

end BMSZ.Howe.HilbertOrbit.Model
