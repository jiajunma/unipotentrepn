import CombUnipotent.Theory.TypeAPacketColumns

/-! # The weakly fair realization from the signed count -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift GoodUnitary.Fair

namespace UnitaryFamily
variable {C : UnitaryFamily} {F : Derived} {t : PUP}

theorem occurrence_pull {G : Type} [Group G] {X Y Z : Action G}
    (m : Action.Match X Y) (h : Occurs Y Z) : Occurs X Z := by
  obtain ⟨f,hf,hn⟩ := h
  refine ⟨f.comp m.f,?_,?_⟩
  · intro g x
    rw [ContinuousLinearMap.comp_apply,m.intertwines,hf]
    rfl
  · intro he
    apply hn
    ext y
    obtain ⟨x,rfl⟩ := m.onto y
    exact DFunLike.congr_fun he x

namespace Columns
variable (B : Columns C F t)

theorem occurs (o : Labels t) :
    Occurs (C.M.rep t.group (B.label o).val)
      (Column (D := C.data) C.coordinates F t o) :=
  occurrence_pull (B.comparison o) (B.occurrence o)

include B in
theorem count :
    Nat.card (Labels t) = Nat.card (C.data.Packet t.group t.shape.colLens) :=
  (signed_count t).trans
    (B.point.count B.counting.filtration B.counting.families B.counting.cartans).symm

theorem parameters : Function.Bijective B.label := by
  let : Fintype (C.data.Packet t.group t.shape.colLens) := B.point.problem.model.irreds
  exact TypeA.complete B.injective B.count

include B in
theorem realization (x : C.data.Packet t.group t.shape.colLens) :
    Realized F (C.coordinates t.group) (C.M.rep t.group x.val) t.shape.colLens := by
  obtain ⟨o,rfl⟩ := B.parameters.2 x
  exact ⟨ordered t o,ordered_lengths t o,_,(ordered t o).canonical (ordered_good t o),B.occurs o⟩

include B in
theorem form (hv : Vogan F) (x : C.data.Packet t.group t.shape.colLens) :
    Unitarizable (C.M.rep t.group x.val) :=
  (B.realization x).unitary hv x.property.1.2

end Columns

/-- The good-parity classification follows from the local column data
for the good-parity problems, with no classification input on packets. -/
theorem classify (h : ∀ t, Nonempty (Columns C F t)) :
    Classification C.data C.coordinates F :=
  fun t x ↦ (h t).some.realization x

def fair (hv : Vogan F) (h : ∀ t, Nonempty (Columns C F t)) :
    GoodUnitary.Fair.Models C.data :=
  ⟨C.coordinates,F,hv,classify h⟩

end UnitaryFamily

end BMSZ.Theory.TypeAPacket
