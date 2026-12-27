import CombUnipotent.Theory.MixedParameterLinearSeries

/-! # The linear packet on the prescribed scalar models -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open TypeAPacket
variable {L : A.Linear} {F : Linear.Family L}

namespace Series
variable {d : Variety F} (S : Series F) (a : Standard d S)
  (b : F.frame.Atlas F.rep) (r : F.frame.Differentiated)

/-- Vogan's uniqueness on the unordered real factors suffices. -/
def segments : Linear.Segments F where
  atlas := b
  regular := r
  induced := S.action
  sections p := (S.sections p).sectionModel
  member := S.member
  simple := a.simple
  central p := ⟨(r _ (S.member p)).some,S.central a p _⟩
  support p := S.bound a p (r _ (S.member p)).some
  separate := a.unique.separate

def on_representative (p : Linear.Paint L) : Scalar S.integration p
    (F.rep ((S.segments a b r).label p).val) :=
  (S.sections p).along ((S.segments a b r).comparison p)

variable (hf : L.model.Filtration) (hd : L.model.FamiliesA) (hc : L.Cartans)

def paints : Linear.Paint L ≃ F.Packet :=
  Equiv.ofBijective _ ((S.segments a b r).parameters_of_point hf hd hc)

include a b r hf hd hc in
theorem packet :
    ∃ e : Linear.Paint L ≃ F.Packet, ∀ p,
      Nonempty (Scalar S.integration p (F.rep (e p).val)) ∧
      UnitaryLift.Unitarizable (F.rep (e p).val) := by
  exact ⟨S.paints a b r hf hd hc,fun p ↦
    ⟨⟨S.on_representative a b r p⟩,(S.on_representative a b r p).unitarizable⟩⟩

end Series
end Segment

end BMSZ.Theory.MixedParameter
