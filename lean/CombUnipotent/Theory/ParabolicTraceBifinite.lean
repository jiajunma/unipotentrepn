import CombUnipotent.Theory.ParabolicTraceFubini
import CombUnipotent.Theory.ParabolicTraceFinite

/-! # Comparison of the two finite-rank traces for ordinary normalized induction -/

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
namespace Normalized
variable {c : Chart p} {X : Action M} {Y : Action G} (v : Normalized c X Y)
variable [IsTopologicalGroup M] [BorelSpace M]
  [LocallyCompactSpace M] [SecondCountableTopology M]
  [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
  [LocallyCompactSpace G] [SecondCountableTopology G]
variable [PolynormableSpace ℂ X.V] [FirstCountableTopology X.V] [SeparatingDual ℂ X.V]
  (hc : @CompleteSpace X.V (IsTopologicalAddGroup.rightUniformSpace _))
  {f : p.target.test} (hf : Continuous f.val) (hs : HasCompactSupport f.val)
include hc hf hs
variable [PolynormableSpace ℂ Y.V] [FirstCountableTopology Y.V]
  (hd : @CompleteSpace Y.V (IsTopologicalAddGroup.rightUniformSpace _))
include hd
include v

set_option maxHeartbeats 1200000 in
theorem bifinite (ha : Admissible p.K Y) (hl : LeftSmooth f.val) (hb : Bifinite p.K f.val)
    (ts : FiniteRule c.dm p.source X) (tt : FiniteRule c.dg p.target Y) :
    p.target.trace Y f = p.source.trace X (p.constantTerm f) := by
  let : UniformSpace X.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup X.V := isUniformAddGroup_of_addCommGroup
  let : UniformSpace Y.V := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup Y.V := isUniformAddGroup_of_addCommGroup
  let _ := c.compact
  let _ := c.toMeasures.haarK
  let : SecondCountableTopology p.K := inferInstanceAs (SecondCountableTopology (p.K : Set G))
  obtain ⟨D,h⟩ := v.finite hc hf hs ha hl hb
  let C := v.compactEval
  have hw : ∀ k t x L, v.kernel f k t x L =
      ∑ i, D.b i t * D.d i x * L (C.ev k (D.v i)) := h
  refine Eq.trans ?_ ((same_trace c.dk C D).trans (Eq.symm ?_))
  · let S : Set (Y.V →L[ℂ] ℂ) :=
      {L | ∃ (k : p.K) (l : X.V →L[ℂ] ℂ), l.comp (v.ev k.val) = L}
    apply tt f D.J D.finite D.v (functional c.dk C D) S
    · intro y hy
      apply C.separate
      intro k
      by_contra ne
      obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) ne
      exact hL (hy (L.comp (v.ev k.val)) ⟨k,L,rfl⟩)
    rintro y _ ⟨k,L,rfl⟩
    exact (v.target_integral hf hs y k L).trans (apply_kernel c.dk C D hw y k L)
  apply ts (p.constantTerm f) D.J D.finite (fibre c.dk C D) D.d Set.univ
  · intro x hx
    by_contra ne
    obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) (V := X.V) ne
    exact hL (hx L (Set.mem_univ _))
  intro x L _
  exact (v.source_integral hf hs x L).trans (diagonal c.dk C D hw x L)

end Normalized

end BMSZ.Theory.CharacterSpace.Parabolic
