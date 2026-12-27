import CombUnipotent.Theory.TypeAPacketSections

/-! # The class of a normalized induced action -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift InducedUnitary GoodUnitary

namespace UnitaryFamily
variable {C : UnitaryFamily} {xs g b : DualPart} {hs : xs.SortedGE}
  {cv : Bool} {pq : Signs} {P : A.Unitary hs cv pq}
  {E : C.Place P} {s : Split xs (required cv xs) g b}

/-- The data on actual smooth representations, before passing to classes.
The inputs concerning the induced actions are irreducibility in the
ordinary CW category, the central character and the orbit bound. -/
structure Series (E : C.Place P) (s : Split xs (required cv xs) g b) where
  Q : A.Unitary s.sortedG cv (residual pq b.sum)
  small : C.Place Q
  atlas : (C.frame (cv,pq)).Atlas (C.M.rep (cv,pq))
  regular : (C.frame (cv,pq)).Differentiated
  induced : C.data.Packet (cv,residual pq b.sum) g → Action (C.M.G (cv,pq))
  smooth : Witt.Smooth b (C.coordinates (cv,pq)) (C.coordinates (cv,residual pq b.sum))
    (fun v ↦ C.M.rep (cv,residual pq b.sum) v.val) induced
  member : ∀ v, induced v ∈ (C.frame (cv,pq)).cw
  simple : ∀ v, (induced v).Simple
  central : ∀ v, ∃ q : (C.frame (cv,pq)).Regular (induced v), q.Central xs
  support : ∀ v, C.bound (cv,pq) xs (induced v)

namespace Series
variable (S : Series E s) (v : C.data.Packet (cv,residual pq b.sum) g)

theorem genuine : (C.deck (cv,pq)).Genuine (S.induced v) :=
  S.smooth.genuine v (C.genuine _ _ v)

theorem special : (C.frame (cv,pq)).Special (C.deck (cv,pq)) xs (S.induced v) :=
  (E.geometry.identifies _).mp
    ⟨⟨S.member v,S.genuine v,S.simple v⟩,S.central v,S.support v⟩

def relates (u : C.data.Packet (cv,pq) xs) : Prop :=
  Nonempty (Action.Match (C.M.rep (cv,pq) u.val) (S.induced v))

theorem exists_match : ∃ u, S.relates v u := by
  obtain ⟨x,⟨m⟩⟩ := S.atlas.realizes S.regular (S.special v)
  exact ⟨C.classes (cv,pq) xs x,⟨inverse m⟩⟩

theorem unique {u w : C.data.Packet (cv,pq) xs}
    (hu : S.relates v u) (hw : S.relates v w) : u = w := by
  obtain ⟨m⟩ := hu
  obtain ⟨n⟩ := hw
  apply Subtype.ext
  exact S.atlas.separate u.val w.val u.prop.1.1.1 w.prop.1.1.1
    u.prop.1.2 w.prop.1.2 ⟨compose m (inverse n)⟩

theorem normalized {u : C.data.Packet (cv,pq) xs} (hu : S.relates v u) :
    Normalized S.smooth.linear (C.M.rep (cv,residual pq b.sum) v.val)
      (C.M.rep (cv,pq) u.val) := by
  obtain ⟨m⟩ := hu
  exact S.smooth.matched v m

end Series
end UnitaryFamily

end BMSZ.Theory.TypeAPacket
