import CombUnipotent.Theory.ConstantTermSupport
import CombUnipotent.Theory.DistributionVirtual

/-! # Compare the three trace distributions through a common cuspidal Levi -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open MeasureTheory
namespace CharacterSpace.Parabolic

attribute [local instance] measK measN

variable {G M H : Type} [Group G] [Group M] [Group H]
    {p : Parabolic M G} {q : Parabolic H M} {d : Parabolic H G}

/-- Usual topology, Haar finiteness, and smooth compactly supported
test functions on the group upstairs. Only continuity is used. -/
structure Tests (d : Parabolic H G) where
  [top : TopologicalSpace G]
  [grp : IsTopologicalGroup G]
  [compact : CompactSpace d.K]
  [opens : OpensMeasurableSpace (d.K × d.N)]
  [finite : IsFiniteMeasureOnCompacts (d.dk.prod d.dn)]
  closed : IsClosed (d.N : Set G)
  continuous : ∀ f : d.target.test, Continuous f.val
  small : ∀ f : d.target.test, HasCompactSupport f.val

theorem Tests.transitivity (t : Tests d) (c : Chain p q d)
    (f : d.target.test) : q.raw (p.raw f.val) = (d.constantTerm f).val := by
  let := t.top
  let := t.grp
  let := t.compact
  let := t.opens
  let := t.finite
  rw [raw_eq]
  funext h
  exact c.transitive (c.absolute t.closed (t.continuous f) (t.small f) h)

theorem test_of_eq {X Y : CharacterSpace G} (e : X = Y) (f : X.test) :
    ∃ g : Y.test, g.val = f.val := by subst Y; exact ⟨f,rfl⟩

theorem read_of_eq {X Y : CharacterSpace G} (e : X = Y) {I : Type}
    (π : I → Action G) (a : I →₀ ℂ) (f : X.test) (g : Y.test)
    (h : f.val = g.val) : X.record π a f = Y.record π a g := by
  subst Y
  rw [Subtype.ext h]

/-- Equality is required only for the three ambient test spaces and
character operations, before specifying either standard module. -/
structure Stages (p : Parabolic M G) (q : Parabolic H M) (d : Parabolic H G) where
  chain : Chain p q d
  tests : Tests d
  top : p.target = d.target
  middle : p.source = q.target
  bottom : q.source = d.source

namespace Stages
variable (t : Stages p q d) {I J L : Type} {π : I → Action G} {σ : J → Action M}
  {τ : L → Action H} {a : I →₀ ℂ} {b : J →₀ ℂ} {z : L →₀ ℂ}

include t in
theorem comparison
    (small : q.transfer (q.source.record τ z) = q.target.record σ b)
    (direct : d.transfer (d.source.record τ z) = d.target.record π a) :
    p.transfer (p.source.record σ b) = p.target.record π a := by
  ext f
  obtain ⟨u,hu⟩ := test_of_eq t.top f
  obtain ⟨v,hv⟩ := test_of_eq t.middle (p.constantTerm f)
  have ht : (q.constantTerm v).val = (d.constantTerm u).val := by
    rw [raw_eq v, hv, raw_eq (p := p), ← hu, t.tests.transitivity t.chain]
  change p.source.record σ b (p.constantTerm f) = _
  rw [read_of_eq t.middle σ b _ v hv.symm,← small,read_of_eq t.top π a _ u hu.symm,← direct]
  exact read_of_eq t.bottom τ z _ _ ht

end Stages
end CharacterSpace.Parabolic

end BMSZ.Theory
