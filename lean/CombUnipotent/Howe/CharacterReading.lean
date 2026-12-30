import CombUnipotent.Howe.CharacterSpecial

/-! # The smooth part of a character reading -/

namespace BMSZ.Theory.CharacterSpace
open Analysis (Kind)
open Analysis.SectionTen.InductionStep ClassicalGroup
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open BMSZ.Howe.SmoothTower (range_invariant)
open Orbit InducedUnitary Orthogonal
open UnitaryLift (ShortExact)
open Langlands (pull)
open FinalTwist (determinant)
open FineCW (induced inChart extension includeOrigin readOrigin)

variable {G : Type} [Group G] {A F : CharacterSpace G}

/-- Make the given embedding the left map of a strict short exact sequence.
Closure therefore applies to the original source, with its own topology. -/
theorem member_of_embedding (c : A.ClosedUnderSubobjects)
    {Y X : Action G} (x : X ∈ A.cw) (f : Y.V →L[ℂ] X.V)
    (e : Y.Intertwines X f) (k : Topology.IsClosedEmbedding f) : Y ∈ A.cw := by
  let M := f.toLinearMap.range
  obtain ⟨hc, hs⟩ := range_invariant f e k
  let Z := WavefrontRow.Incidence.Germs.action (Globalization.quotient (operators X) M hs)
  let t : ShortExact Y X Z :=
    { i := f
      q := M.mkQL
      inc := e
      proj := fun _ _ ↦ rfl
      closed := k
      openMap := M.isOpenMap_mkQ
      onto := M.mkQ_surjective
      exactness := by
        change M.mkQ.ker = M
        exact Submodule.ker_mkQ M }
  exact c t x

/-- Preserve the very same series when all its terms belong to a larger category. -/
theorem length_mono (inc : A.cw ⊆ F.cw) {X : Action A.category.G}
    (l : GoodCoinvariant.Length A.category X) : GoodCoinvariant.Length F.category X := by
  induction l with
  | zero h => exact .zero h
  | step u v w e s _ ih => exact .step (inc u) (inc v) (inc w) e s ih

variable {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {B : GoodTower.Atlas T}

/-- A reading which admits the representatives admits the pullback of
every object of their complete smooth atlas. -/
theorem atlas_pull_member {f : G →* T.G s z}
    (member : ∀ x ∈ T.cw s z, pull f (T.rep s z x) ∈ A.cw)
    (c : A.ClosedUnderSubobjects) {X : Action (T.G s z)} (x : X ∈ (B s z).cw) :
    pull f X ∈ A.cw := by
  obtain ⟨j, hj, ⟨e⟩⟩ := (B s z).complete X x
  exact member_of_embedding c (member j hj) e.f (fun g ↦ e.intertwines (f g))
    (GoodTower.equivalence e).toHomeomorph.isClosedEmbedding

variable {S : Stage} {d : S.toClassicalGroup.CoverData}
    {u : Position C S s z} {H : CharacterSpace (SpecialGroup S)}

/-- The reverse object comparison on the full stage follows from the
membership and closure clauses already used to read its characters. -/
theorem full_of_reading
    (m : ∀ X, X ∈ (B s z).cw ↔ CasselmanWallach d (operators (pull u.group.toMonoidHom X)))
    {A : CharacterSpace S.G}
    (member : ∀ x ∈ T.cw s z, pull u.group.toMonoidHom (T.rep s z x) ∈ A.cw)
    (c : A.ClosedUnderSubobjects) (cw : ∀ X ∈ A.cw, inChart u X ∈ (B s z).cw) :
    FinePure.Category A ∧ A.category.FiniteLength := by
  have p (X : Action S.G) : X ∈ A.cw ↔ CasselmanWallach d (operators X) := by
    refine ⟨fun x ↦ (inChart_iff m X).mp (cw X x), fun x ↦ ?_⟩
    have h := atlas_pull_member (B := B) member c ((inChart_iff m X).mpr x)
    rwa [show pull u.group.toMonoidHom (inChart u X) = X from GoodCoinvariant.undo_chart u.group.symm X] at h
  exact ⟨category_of_real_chart A d (MulEquiv.refl _) p,
    finite_of_real_chart A d (MulEquiv.refl _) p⟩

/-- At the special group use the identity coordinate of the induction.
This is the reverse of the extension test used by the ordinary fine model. -/
theorem member_of_extension
    (member : ∀ x ∈ T.cw s z, pull (specialMap u) (T.rep s z x) ∈ H.cw)
    (c : H.ClosedUnderSubobjects) {Y : Action (SpecialGroup S)}
    (x : extension u Y ∈ (B s z).cw) : Y ∈ H.cw := by
  let δ := (determinant S).val
  have hx := atlas_pull_member (B := B) member c x
  refine member_of_embedding c hx (includeOrigin δ Y) ?_
    ((FineCW.left δ Y).isClosedEmbedding (readOrigin δ Y).continuous
      (includeOrigin δ Y).continuous)
  intro g y
  change _ = (induced δ Y).act (u.group.symm (u.group g.val)) (includeOrigin δ Y y)
  rw [u.group.symm_apply_apply]
  exact FineCW.intertwines δ Y g y

/-- With the forward extension test, quotient closure as well as
finite length follows on the entire special character space. -/
theorem special_of_reading (h : s = .B ∨ s = .D)
    (m : ∀ X, X ∈ (B s z).cw ↔ CasselmanWallach d (operators (pull u.group.toMonoidHom X)))
    (member : ∀ x ∈ T.cw s z, pull (specialMap u) (T.rep s z x) ∈ H.cw)
    (c : H.ClosedUnderSubobjects) (cw : ∀ Y ∈ H.cw, extension u Y ∈ (B s z).cw) :
    FinePure.Category H ∧ H.category.FiniteLength := by
  have hs : S.sig.kind = .B ∨ S.sig.kind = .D := by rw [u.kind]; exact h
  have p (Y : Action (SpecialGroup S)) : Y ∈ H.cw ↔
      CasselmanWallach d (operators (induced (determinant S).val Y)) :=
    (show Y ∈ H.cw ↔ extension u Y ∈ (B s z).cw from
      ⟨cw Y, member_of_extension (B := B) member c⟩).trans (extension_iff m Y)
  have k := category_of_special (A := H) (d := d) p
  exact ⟨k, finite_of_special (d := d) hs k (fun Y ↦ (p Y).mp)⟩

/-- Without a forward test on the whole reading its native smooth
objects still have a series in it. Keep the tests and traces unchanged. -/
theorem length_in_reading (h : s = .B ∨ s = .D)
    (m : ∀ X, X ∈ (B s z).cw ↔ CasselmanWallach d (operators (pull u.group.toMonoidHom X)))
    (member : ∀ x ∈ T.cw s z, pull (specialMap u) (T.rep s z x) ∈ H.cw)
    (c : H.ClosedUnderSubobjects) {Y : Action (SpecialGroup S)}
    (a : CasselmanWallach d (operators (induced (determinant S).val Y))) :
    Y ∈ H.cw ∧ GoodCoinvariant.Length H.category Y := by
  have hs : S.sig.kind = .B ∨ S.sig.kind = .D := by rw [u.kind]; exact h
  let F : CharacterSpace (SpecialGroup S) :=
    { H with cw := {Z | CasselmanWallach d (operators (induced (determinant S).val Z))} }
  have k : FinePure.Category F := category_of_special (d := d) (fun _ ↦ Iff.rfl)
  have l := finite_of_special (d := d) hs k (fun _ y ↦ y)
  have inc : F.cw ⊆ H.cw := fun {Z} hz ↦
    member_of_extension (B := B) member c ((extension_iff m Z).mpr hz)
  exact ⟨inc a, length_mono (A := F) (F := H) inc (l Y a)⟩

end BMSZ.Theory.CharacterSpace
