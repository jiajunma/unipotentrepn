import CombUnipotent.Howe.CompactJetStrong

/-!
# From compact axes to all real one-parameter subgroups

All orders and all mixed words are allowed. Restriction to a
chosen basis of the compact Lie algebra suffices even for the full real group.
-/

noncomputable section
namespace BMSZ.Howe.CompactJet
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.StarExact.Decay Theory.GoodSobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Theta Analysis.OpenCell.Closure Theory.GoodIntegral.Generation Theory.GoodOscillator

variable {S : ClassicalGroup} {d : S.CoverData} (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
  (a : CasselmanWallach d π)
variable {H : Form E} (j : UnitaryForm.Space H) (u : UnitaryForm (fun g ↦ π g) H)

variable (S) in
abbrev Lines := {p : ℝ → S.G // Direction p}

def allLines (p : Lines S) : ℝ → S.G := p.val

include a in
theorem operator_exists (p : Lines S) :
    ∃ T : E →L[ℂ] E, ∀ x, Tendsto (delta (fun t ↦ π (p.val t) x)) atTop (𝓝 (T x)) := by
  have := a.poly
  have := a.separated
  have := a.count
  have hc := a.complete
  rw [IsUniformAddGroup.rightUniformSpace_eq] at hc
  have := Analysis.SectionTen.Moment.separating (X := E)
  exact (Sobolev.weak_directions a _ p.property).derivative

def derivative (a : CasselmanWallach d π) (p : Lines S) : E →L[ℂ] E :=
  (operator_exists a p).choose

theorem all_derivatives (x : E) (p : Lines S) (l : List (Lines S)) (s : ℝ) :
    HasDerivAt (fun t ↦ (bridge a j u).act (p.val t)
      (j.embed (op (derivative a) l x)))
      ((bridge a j u).act (p.val s) (j.embed (op (derivative a) (p :: l) x))) s :=
  strong_embedded a j u p.property (operator_exists a p).choose_spec _ s

theorem all_jet (x : E) : StrongJet (bridge a j u).act allLines
    (fun l ↦ j.embed (op (derivative a) l x)) :=
  fun p l ↦ derivative_zero a j u p.property (operator_exists a p).choose_spec
    (op (derivative a) l x)

theorem restrict_axes (y : j.H) (h : StrongVector (bridge a j u).act allLines y) :
    StrongVector (bridge a j u).act (axes d A) y :=
  h.reindex _ _ (fun i ↦ ⟨axes d A i,axes_direction d A i⟩)

theorem all_iff (y : j.H) :
    StrongVector (bridge a j u).act allLines y ↔ y ∈ Set.range j.embed := by
  constructor
  · let B := (CartanAxes.exists_axes S.space S.sig).some
    exact fun h ↦ (vector_iff B a j u y).mp (restrict_axes B a j u y h)
  rintro ⟨x,rfl⟩
  exact ⟨_,all_jet a j u x,rfl⟩

theorem compact_iff_all (y : j.H) :
    StrongVector (bridge a j u).act (axes d A) y ↔
      StrongVector (bridge a j u).act allLines y :=
  (vector_iff A a j u y).trans (all_iff a j u y).symm

end BMSZ.Howe.CompactJet
