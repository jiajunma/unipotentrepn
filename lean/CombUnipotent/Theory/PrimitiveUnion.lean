import CombUnipotent.Theory.PrimitiveOriented

/-! # In the fixed case annihilation by the intersection is precisely the disjoint union -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open _root_.ILS FinalTwist MeasureTheory
open Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual Topology

variable {T : Tower} {C : Charts T} {S : Stage} {a : T.A} {s : Kind} {z : Signs}
    {u : Position C S s z} {X : Smooth S}
open Annihilator

namespace Position.FixedPair

variable {C' : Charts T} (p : FixedPair u C')

theorem union_action (q : u.Regular a) (hi : T.Irr s z a) :
    p.both ⊆ annihilator q.d ↔ ideal q.d = p.I ∨ ideal q.d = p.J := by
  let : UniformSpace (T.rep s z a).V := IsTopologicalAddGroup.rightUniformSpace _
  let : IsUniformAddGroup (T.rep s z a).V := isUniformAddGroup_of_addCommGroup
  have := q.complete
  have := q.poly
  have := q.count
  have := hi.2.1
  have := Analysis.OpenCell.frechet_baire (T.rep s z a).V
  have : SeparatingDual ℂ (T.rep s z a).V := Analysis.SectionTen.Moment.separating
  have he : Fixes (u.action a) q.d p.I := by
    intro g
    obtain ⟨c,hc⟩ := p.stable g
    exact c.moves q.derived hc
  rw [← Annihilator.coe]
  exact Annihilator.union q.derived.derived (simple (u := u) hi) he p.left p.right

/-- The two packets defined by the maximal ideals together give
exactly the representations annihilated by the intersection. -/
theorem union (hr : u.Differentiated) (a : T.A) :
    u.Killed p.both a ↔ C.Belongs S.rows s z a ∨ C'.Belongs S.rows s z a := by
  by_cases ha : a ∈ T.cw s z
  · obtain ⟨q⟩ := hr _ ha
    rw [p.first_iff q,p.second_iff q,q.killed_iff]
    constructor
    · rintro ⟨hi,hg,hk⟩
      exact ((p.union_action q hi).mp hk).imp (fun h ↦ ⟨hi,hg,h⟩) (fun h ↦ ⟨hi,hg,h⟩)
    · rintro (⟨hi,hg,hk⟩|⟨hi,hg,hk⟩)
      · exact ⟨hi,hg,(p.union_action q hi).mpr (Or.inl hk)⟩
      · exact ⟨hi,hg,(p.union_action q hi).mpr (Or.inr hk)⟩
  · refine iff_of_false (fun h ↦ ha h.1.1) ?_
    rintro (h|h)
    · obtain ⟨X,hX,_⟩ := h.stage u
      exact ha (u.presents.mp hX).1
    · obtain ⟨Y,hY,_⟩ := Charts.Belongs.stage (S := withIdeal S p.J) h p.second
      exact ha (p.second.presents.mp hY).1

end Position.FixedPair

end BMSZ.Theory
