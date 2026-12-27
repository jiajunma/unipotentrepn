import CombUnipotent.Theory.TypeAPacketScope

/-! # The real and quaternionic rows from ordinary basic segments -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift

namespace Linear.Segments
variable {L : A.Linear} {F : Family L} (B : Segments F)

/-- Keep the coherent module and replace the class labels and the
parameter map by the actual (2.2) representatives of the segments. -/
abbrev problem : A.Linear := {L with
  model := F.wall.native (F.geometry.classes F.rep)
  parameter := B.label }

def family : GLUnitary.Family B.problem where
  rep x := F.rep x.val

theorem models : B.family.Models := fun p ↦ ⟨B.model p⟩

variable (hf : L.model.Filtration) (hd : L.model.FamiliesA) (hc : L.Cartans)
include B hf hd hc

theorem checked : Checked (.linear B.problem) :=
  ⟨F.wall.translation (F.geometry.classes F.rep),hf,hd,hc,B.injective⟩

theorem parameters_of_point : Function.Bijective B.label :=
  B.problem.classification (F.wall.witness (F.geometry.classes F.rep) hf hd).some hc B.injective

theorem table (D : LocalData) [LocalAssumptions D] :
    Table21 (verified D) F.paper (some (Nat.card (Paint L))) :=
  .linear B.family (Or.inr (B.checked hf hd hc)) (Or.inr B.models)

theorem count_and_form :
    Nat.card F.Packet = Nat.card (Paint L) ∧
      ∀ x : F.Packet, Unitarizable (F.rep x.val) := by
  refine ⟨(Nat.card_congr (Equiv.ofBijective _ (B.parameters_of_point hf hd hc))).symm,?_⟩
  intro x
  exact B.family.unitary_of_surjective B.models (B.parameters_of_point hf hd hc).2 x

theorem action_form {X : Action (Group L)} (hx : X ∈ F.frame.cw) (hs : X.Simple)
    (q : F.frame.Regular X) (hk : ∀ r ∈ F.frame.ideal L.rows, ∀ v, q.d r v = 0) :
    Unitarizable X :=
  B.atlas.unitarizable B.regular ⟨⟨hx,plain_genuine X,hs⟩,q,hk⟩
    (B.count_and_form hf hd hc).2

end Linear.Segments

end BMSZ.Theory.TypeAPacket
