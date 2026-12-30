import CombUnipotent.Howe.RestrictionChains
import CombUnipotent.Howe.RestrictionStage
import CombUnipotent.Howe.GeneratedStep

/-! # The determinant kernel in the orthogonal blocks of Counting

The inclusion is on the given cover and is composed with the specified
tower isomorphism. This comparison needs the full action in smooth
coordinates, with no length hypothesis on its restriction.
-/

namespace BMSZ.Howe.SmoothTower

open Analysis (Kind)
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.InducedUnitary Theory.Orthogonal Orbit Restriction
open Theory.GoodIntegral.OscillatorChoice.Rallis.CW.Images (embedded_chains)

variable {S : Stage} {d : S.toClassicalGroup.CoverData}

/-- Restrict from the full stage to its actual special group, including
the empty stage where the determinant is trivial. -/
theorem special_chains (h : S.sig.kind = .B ∨ S.sig.kind = .D) {X : Action S.G}
    (a : CasselmanWallach d (operators X)) :
    ACC (operators (Langlands.pull (SpecialGroup S).subtype X)) ∧
      WellFounded ((· < ·) : Invariant (operators (Langlands.pull (SpecialGroup S).subtype X)) →
        _ → Prop) := by
  by_cases t : S.sig.kind = .B ∨ S.sig.kind = .D ∧ S.rows ≠ []
  · obtain ⟨r, hr⟩ := orthogonal_odd t
    exact restricted_chains a (SpecialGroup S).subtype (FinalTwist.determinant S).val
      (FinalTwist.continuous_det S) (fun g ↦ Orthogonal.sign g)
      (Subgroup.range_subtype (SpecialGroup S)) r hr
  have hd := h.resolve_left (fun hb ↦ t (.inl hb))
  have he : S.rows = [] := by
    by_contra hn
    exact t (.inr ⟨hd, hn⟩)
  exact surjective_chains _ (empty_D_full hd he) X a.chains.1 a.chains.2

variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs}

/-- The pullback along the subgroup map in the character block uses
the unchanged full representation in the group coordinates of the stage. -/
theorem specialMap_chains (u : Position C S s z) (h : s = .B ∨ s = .D)
    (X : Action (T.G s z))
    (a : CasselmanWallach d (operators (Langlands.pull u.group.toMonoidHom X))) :
    ACC (operators (Langlands.pull (specialMap u) X)) ∧
      WellFounded ((· < ·) : Invariant (operators (Langlands.pull (specialMap u) X)) →
        _ → Prop) := by
  have hs : S.sig.kind = .B ∨ S.sig.kind = .D := by rw [u.kind]; exact h
  exact special_chains hs a

/-- Arbitrary closed subrepresentations can be tested inside the restriction.
There is no need to choose a full-group action on their spaces. -/
theorem specialMap_subobject (u : Position C S s z) (h : s = .B ∨ s = .D)
    (X : Action (T.G s z))
    (a : CasselmanWallach d (operators (Langlands.pull u.group.toMonoidHom X)))
    {Y : Action (SpecialGroup S)} (f : Y.V →L[ℂ] X.V)
    (hf : Y.Intertwines (Langlands.pull (specialMap u) X) f)
    (he : Topology.IsClosedEmbedding f) :
    ACC (operators Y) ∧ WellFounded ((· < ·) : Invariant (operators Y) → _ → Prop) := by
  have w := specialMap_chains u h X a
  exact embedded_chains f hf he w.1 w.2

/-- In particular every prescribed orthogonal summand inherits both conditions. -/
theorem special_piece_chains {u : Position C S s z} (h : s = .B ∨ s = .D)
    {x : T.A} {Y : Action (SpecialGroup S)} (p : Piece u x Y)
    (a : CasselmanWallach d (operators (Langlands.pull u.group.toMonoidHom (T.rep s z x)))) :
    ACC (operators Y) ∧ WellFounded ((· < ·) : Invariant (operators Y) → _ → Prop) := by
  have hl : Function.LeftInverse p.project p.embed := p.left
  exact specialMap_subobject u h (T.rep s z x) a p.embed p.embedding
    (hl.isClosedEmbedding p.project.continuous p.embed.continuous)

end BMSZ.Howe.SmoothTower
