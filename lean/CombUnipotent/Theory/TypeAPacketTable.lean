import CombUnipotent.Theory.TypeAPacketGeometric

/-! # The realized unitary rows of Table 2.1 -/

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

namespace Place

/-- Only the actually occurring mixed case needs an induction model. -/
def AllSeries (E : C.Place P) : Prop :=
  ∀ g b (s : Split xs (required cv xs) g b), b ≠ [] →
    b.sum + DualPart.Iteration.evenRowSum g ≤ min pq.1 pq.2 →
    ∃ S : Series E s, S.Geometric

variable {D : LocalData}

theorem AllSeries.models (h : E.AllSeries) (c : E.Counting) :
    ∀ g b, Split xs (required cv xs) g b → b ≠ [] →
      b.sum + DualPart.Iteration.evenRowSum g ≤ min pq.1 pq.2 →
      Nonempty (Registered (verified D) C.data xs cv pq) := by
  intro x y t hy hl
  obtain ⟨S,hS⟩ := h x y t hy hl
  exact ⟨hS.registered c hy (le_trans (Nat.le_add_right _ _) hl)⟩

theorem AllSeries.input [hATranslation : Fact (LocalData.ATranslationOn D)]
    [hAFiltration : Fact (LocalData.AFiltrationOn D)]
    [hAFamilies : Fact (LocalData.AFamiliesOn D)]
    [hACartans : Fact (LocalData.ACartansOn D)] (h : E.AllSeries)
    (hf : C.data ∈ D.unitaryLifts ∪ D.unitaryPackets)
    (hp : A.Problem.unitary P ∈ D.typeA) : UnitaryInput (verified D) C.data P :=
  ⟨hf,Or.inl hp,⟨E.index (A.Unitary.witness hp).some⟩,h.models (E.counting hp)⟩

theorem AllSeries.table [hATranslation : Fact (LocalData.ATranslationOn D)]
    [hAFiltration : Fact (LocalData.AFiltrationOn D)]
    [hAFamilies : Fact (LocalData.AFamiliesOn D)]
    [hACartans : Fact (LocalData.ACartansOn D)] (h : E.AllSeries)
    (hf : C.data ∈ D.unitaryLifts ∪ D.unitaryPackets)
    (hp : A.Problem.unitary P ∈ D.typeA) :
    Table21 (verified D) (.unitary C.data xs cv pq) (some (unitaryCount cv xs pq)) :=
  .unitary (h.input hf hp)

/-- Alternatively start with the ordinary point and the top-cell theorem
where it applies, without any separate registered counting problem. -/
theorem AllSeries.nativeInput (h : E.AllSeries)
    (hf : C.data ∈ D.unitaryLifts ∪ D.unitaryPackets)
    (c : E.Counting) (ht : TypeA.Good cv xs → E.problem.TopCells) :
    UnitaryInput (verified D) C.data E.problem :=
  ⟨hf,c.register ht,⟨Equiv.refl _⟩,h.models c⟩

theorem AllSeries.nativeTable  (h : E.AllSeries)
    (hf : C.data ∈ D.unitaryLifts ∪ D.unitaryPackets)
    (c : E.Counting) (ht : TypeA.Good cv xs → E.problem.TopCells) :
    Table21 (verified D) (.unitary C.data xs cv pq) (some (unitaryCount cv xs pq)) :=
  .unitary (h.nativeInput hf c ht)

theorem AllSeries.count_and_form [hUnitaryFair : Fact (LocalData.UnitaryFairOn D)]
    [hAFiltration : Fact (LocalData.AFiltrationOn D)]
    [hAFamilies : Fact (LocalData.AFamiliesOn D)]
    [hACartans : Fact (LocalData.ACartansOn D)] (h : E.AllSeries)
    (hf : C.data ∈ D.unitaryLifts ∪ D.unitaryPackets)
    (hp : A.Problem.unitary P ∈ D.typeA) :
    Nat.card (C.Packet (cv,pq) xs) = unitaryCount cv xs pq ∧
      ∀ x : C.Packet (cv,pq) xs, Unitarizable (C.M.rep (cv,pq) x.val) := by
  let c := E.counting hp
  refine ⟨(Nat.card_congr (C.classes _ _)).trans (E.count c.filtration c.families c.cartans), ?_⟩
  intro x
  refine GoodUnitary.direct (UnitaryLift.Data.standard_of_models (hUnitaryFair.out C.data hf))
    hs P.positive ?_ ?_ (C.classes _ _ x)
  · intro hn
    rw [← E.count c.filtration c.families c.cartans]
    let : Fintype (C.data.Packet (cv,pq) xs) := E.problem.model.irreds
    exact Nat.card_pos
  · intro g b s hb hl
    obtain ⟨S,hS⟩ := h g b s hb hl
    have fit := le_trans (Nat.le_add_right _ _) hl
    obtain ⟨a,ha⟩ := hS.classification c fit
    exact ⟨S.reduction fit,rfl,rfl,rfl,⟨S.mixed fit⟩,fun u ↦
      ⟨a.symm u,(ha _ _).mpr (a.apply_symm_apply u)⟩⟩

end Place
end UnitaryFamily

end BMSZ.Theory.TypeAPacket
