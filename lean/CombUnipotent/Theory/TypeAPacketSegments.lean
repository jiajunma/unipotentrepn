import CombUnipotent.Theory.TypeAPacketLinear

/-! # Completeness from distinct basic segments and the count -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift

namespace Linear
variable {L : A.Linear} {F : Family L}

/-- Smooth basic segments with Vogan's irreducibility and separation.
The hypothesis on infinitesimal character and associated variety is
at the ordinary point, before passing to the maximal ideal. -/
structure Segments (F : Family L) where
  atlas : F.frame.Atlas F.rep
  regular : F.frame.Differentiated
  induced : Paint L → Action (Group L)
  sections : ∀ p, GLUnitary.FromCharacter (GLUnitary.parabolic L.quaternionic L.rows)
    (GLUnitary.inducing L.quaternionic p) (induced p)
  member : ∀ p, induced p ∈ F.frame.cw
  simple : ∀ p, (induced p).Simple
  central : ∀ p, ∃ q : F.frame.Regular (induced p), q.Central L.rows
  support : ∀ p, F.bound (induced p)
  separate : ∀ p q, Nonempty (Action.Match (induced p) (induced q)) → p = q

namespace Segments
variable (B : Segments F)

theorem special (p : Paint L) : F.frame.Special (plain _) L.rows (B.induced p) :=
  (F.geometry.identifies _).mp
    ⟨⟨B.member p,plain_genuine _,B.simple p⟩,B.central p,B.support p⟩

theorem exists_match (p : Paint L) :
    ∃ x : F.Packet, Nonempty (Action.Match (F.rep x.val) (B.induced p)) := by
  obtain ⟨x,⟨m⟩⟩ := B.atlas.realizes B.regular (B.special p)
  exact ⟨x,⟨inverse m⟩⟩

def label (p : Paint L) : F.Packet := (B.exists_match p).choose

def comparison (p : Paint L) : Action.Match (F.rep (B.label p).val) (B.induced p) :=
  (B.exists_match p).choose_spec.some

theorem injective : Function.Injective B.label := by
  intro p q he
  apply B.separate
  have m := B.comparison p
  rw [he] at m
  exact ⟨compose (inverse m) (B.comparison q)⟩

theorem parameters (w : L.model.Witness) (hc : L.Cartans) :
    Function.Bijective B.label := by
  let : Finite F.Packet := Finite.of_equiv _ (F.classes w)
  let : Finite (Paint L) := Finite.of_injective _ B.injective
  exact TypeA.complete B.injective ((L.count w hc).symm.trans (Nat.card_congr (F.classes w)))

def model (p : Paint L) :
    GLUnitary.FromCharacter (GLUnitary.parabolic L.quaternionic L.rows)
      (GLUnitary.inducing L.quaternionic p) (F.rep (B.label p).val) :=
  characterModel (B.comparison p) (B.sections p)

include B in
theorem class_form (w : L.model.Witness) (hc : L.Cartans) (x : F.Packet) :
    Unitarizable (F.rep x.val) := by
  obtain ⟨p,rfl⟩ := (B.parameters w hc).2 x
  exact (B.model p).unitary (GLUnitary.inducing_norm _ p)

include B in
theorem form (w : L.model.Witness) (hc : L.Cartans) {X : Action (Group L)}
    (hx : X ∈ F.frame.cw) (hs : X.Simple) (q : F.frame.Regular X)
    (hk : ∀ r ∈ F.frame.ideal L.rows, ∀ v, q.d r v = 0) : Unitarizable X :=
  B.atlas.unitarizable B.regular ⟨⟨hx,plain_genuine X,hs⟩,q,hk⟩ (B.class_form w hc)

end Segments
end Linear

end BMSZ.Theory.TypeAPacket
