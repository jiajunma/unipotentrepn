import CombUnipotent.Analysis.NativeRallisGraphScalar

/-! # The exact topological content of character independence for the Rallis family -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two Analysis.StarExact
open Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open MeasureTheory hiding average
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis.CW.Images.Ordinary
open WavefrontRow.Incidence.Germs.Column
open InducedUnitary (operators)
attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {R : ClassicalGroup} {A B : Theory.Action R.G}

namespace Hecke


/-- A condition on two projections of closed subspaces. It makes no
reference to distribution characters or to finite-dimensional traces. -/
def FullGraphs (R : ClassicalGroup) : Prop :=
  ∀ {A B : Theory.Action R.G}, Admitted R A → Admitted R B →
    A.Simple → B.Simple → ∀ N, CommonGraph A B N →
      Function.Surjective (CommonGraph.left N) ∧ Function.Surjective (CommonGraph.right N)

theorem distinct_iff_fullGraphs : Distinct R ↔ FullGraphs R := by
  constructor
  · intro hd A B a b sa sb N p
    obtain ⟨m⟩ := hd a b sa sb (p.trace_eq a b sa sb)
    exact p.both_onto a b sa sb m
  intro h A B a b sa sb e
  obtain ⟨N,p⟩ := graph_of_trace a b sa sb e
  obtain ⟨hl,hr⟩ := h a b sa sb N p
  apply p.match_of_closed a.1.frechet b.1.frechet sa sb
  · have htop : Prod.fst '' (N : Set (A.V × B.V)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨w,hw⟩ := hl x
      exact ⟨w.val,w.prop,hw⟩
    rw [htop]
    exact isClosed_univ
  have htop : Prod.snd '' (N : Set (A.V × B.V)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨w,hw⟩ := hr y
    exact ⟨w.val,w.prop,hw⟩
  rw [htop]
  exact isClosed_univ

theorem independence_iff_fullGraphs :
    (characters R).Independent ↔ FullGraphs R :=
  independence_iff_distinct.trans distinct_iff_fullGraphs

theorem of_closed_projections
    (c : ∀ {A B : Theory.Action R.G}, Admitted R A → Admitted R B →
      A.Simple → B.Simple → Relation.ClosedProjections (operators A) (operators B)) :
    (characters R).Independent := by
  apply independence_iff_distinct.mpr
  intro A B a b sa sb e
  obtain ⟨N,p⟩ := graph_of_trace a b sa sb e
  obtain ⟨hl,hr⟩ := c a b sa sb N p.closed p.stable
  exact p.match_of_closed a.1.frechet b.1.frechet sa sb hl hr

end Hecke
end OscillatorChoice.Rallis.CW.Images.Ordinary
end BMSZ.Theory.GoodIntegral
