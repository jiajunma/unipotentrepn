import CombUnipotent.Howe.CharacterReading
import CombUnipotent.Theory.ReductionSheets
import CombUnipotent.Howe.CharacterTransfer
import CombUnipotent.Theory.PieceOuter
import CombUnipotent.Theory.SectionMaximal

/-! # A single quotient in the oriented character calculation -/

namespace BMSZ.Theory.CharacterSpace
open Analysis (Kind)
open Analysis.SectionTen.InductionStep ClassicalGroup
open Orbit InducedUnitary Orthogonal SmoothInduction
open Langlands (pull)
open UnitaryLift (ShortExact)

variable {S : Stage} {d : S.toClassicalGroup.CoverData}
    {T : Tower} {C : Charts T} {s : Kind} {z : Signs} {u : Position C S s z}
    {X : Action (T.G s z)} {A : CharacterSpace (SpecialGroup S)}
    {U W : Action (SpecialGroup S)}

/-- The mixed target is only required to admit the restricted representatives
and their closed subobjects. The full action supplies the single quotient. -/
theorem length_of_restricted_quotient (h : s = .B ∨ s = .D) {L : GoodTower.Atlas T}
    (m : ∀ V, V ∈ (L s z).cw ↔ CasselmanWallach d (operators (pull u.group.toMonoidHom V)))
    (member : ∀ x ∈ T.cw s z, pull (specialMap u) (T.rep s z x) ∈ A.cw)
    (c : A.ClosedUnderSubobjects) (x : X ∈ (L s z).cw)
    (e : ShortExact U (pull (specialMap u) X) W) :
    W ∈ A.cw ∧ GoodCoinvariant.Length A.category W := by
  obtain ⟨r, _, _⟩ := FineCW.induced_exact (FinalTwist.determinant S).val e
  have b := FineCW.induced_restrict (FinalTwist.determinant S) (FinalTwist.square S) ((m X).mp x)
  have q := (smooth_ends r b).2
  exact length_in_reading (B := L) (u := u) h m member c q

/-- At the exceptional type D flag these membership and closure conditions
are exactly the ones already in the character reading. -/
theorem Reading.oriented_length {xs : DualPart} (ht : TwoOrbits xs s)
    {L : GoodTower.Atlas T}
    (m : ∀ V, V ∈ (L s z).cw ↔ CasselmanWallach d (operators (pull u.group.toMonoidHom V)))
    (r : Reading T s z A) (inc : r.subgroup = specialMap u)
    {j : T.A} (hj : j ∈ T.cw s z)
    (e : ShortExact U (pull (specialMap u) (T.rep s z j)) W) :
    GoodCoinvariant.Length A.category W := by
  have member := r.member
  rw [inc] at member
  exact (length_of_restricted_quotient (L := L) (u := u) (.inr ht.1) m member r.closed
    ((L s z).member j hj) e).2

variable {M N I : Type} [Group M] [Group N] {B : Action N} {Y : Action M}
    {δ : T.G s z →* ℂ} {χ : M →* ℂ}
    (R : Restricted (specialMap u) (MonoidHom.id _) B Y Y X W δ χ)
    (t : S.G)

/-- At the principal half the supplied filtration already does all the
work. The quotient and the conjugate use exactly the same coefficients. -/
theorem principal_half (b : A.Block I) (ad : A.Additive) (i : A.Independent)
    (c : A.ClosedUnderSubobjects) (stable : ∀ V ∈ A.cw, pull (outer t) V ∈ A.cw)
    (dis : b.DisjointPull (outer t)) (v : pull (specialMap u) X ∈ A.cw)
    {m : I →₀ ℕ} (f : A.Filtration b.π W m)
    (ht : R.Half) (odd : δ (u.group t) = -1) :
    b.blockProjection (A.trace (pull (specialMap u) X)) = A.trace W := by
  obtain ⟨e⟩ := R.sequence ht odd (outer_position u t)
  exact b.project_filtered ad i c (outer t) (outer_onto t) stable dis v f e

/-- Read the ordinary quotient in the two-orbit branch. The input
expansion is the one computed by the mixed test on the standard basis. -/
theorem oriented_half {xs : DualPart} (two : TwoOrbits xs s) {L : GoodTower.Atlas T}
    (m : ∀ V, V ∈ (L s z).cw ↔ CasselmanWallach d (operators (pull u.group.toMonoidHom V)))
    (member : ∀ x ∈ T.cw s z, pull (specialMap u) (T.rep s z x) ∈ A.cw)
    (c : A.ClosedUnderSubobjects) (x : X ∈ (L s z).cw)
    (b : A.Block I) (ad : A.Additive) (i : A.Independent)
    (stable : ∀ V ∈ A.cw, pull (outer t) V ∈ A.cw)
    (dis : b.DisjointPull (outer t))
    (ht : R.Half) (odd : δ (u.group t) = -1) {w : I →₀ ℂ} (e : A.trace W = b.expand w) :
    (∃ n, A.Filtration b.π W n ∧ complexify n = w) ∧
      b.blockProjection (A.trace (pull (specialMap u) X)) = A.trace W := by
  obtain ⟨p⟩ := R.sequence ht odd (outer_position u t)
  obtain ⟨y, len⟩ := length_of_restricted_quotient (L := L) (u := u) (.inr two.1) m member c x p
  obtain ⟨n, hn, e'⟩ := b.filtration_of_trace ad i c len y e
  have v := atlas_pull_member (B := L) member c x
  exact ⟨⟨n, hn, e'⟩, principal_half R t b ad i c stable dis v hn ht odd⟩

end BMSZ.Theory.CharacterSpace
