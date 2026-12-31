import CombUnipotent.Theory.TypeAPacketReduction
import CombUnipotent.Theory.TypeAPacketSegments

/-! # Reusing proved instances of the type A hypotheses -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

/-- The data already proved for this counting problem. -/
def Checked (P : A.Problem) : Prop :=
  P.OnModel A.Model.Translation ∧ P.OnModel A.Model.Filtration ∧
  P.OnModel A.Model.FamiliesA ∧ P.Cartans ∧
    match P with
    | .linear L => L.Vogan
    | .unitary (xs := xs) (cv := cv) M => TypeA.Good cv xs → M.TopCells

/-- Close only the three type A registers under facts with proofs.
All other registers are unchanged. -/
abbrev verified (D : LocalData) : LocalData := { D with
  typeA := D.typeA ∪ {P | Checked P}
  reductions := D.reductions ∪ {J | J.Lands ∧ J.Barbasch}
  linearFamilies := fun L ↦ D.linearFamilies L ∪ {F | F.Models} }

variable {D : LocalData}

theorem liftATranslation [h : Fact (LocalData.ATranslationOn D)] :
    Fact (LocalData.ATranslationOn (verified D)) :=
  ⟨fun u e ↦ e.elim (h.out u) (fun p ↦ p.1)⟩

theorem liftAFiltration [h : Fact (LocalData.AFiltrationOn D)] :
    Fact (LocalData.AFiltrationOn (verified D)) :=
  ⟨fun u e ↦ e.elim (h.out u) (fun p ↦ p.2.1)⟩

theorem liftAFamilies [h : Fact (LocalData.AFamiliesOn D)] :
    Fact (LocalData.AFamiliesOn (verified D)) :=
  ⟨fun u e ↦ e.elim (h.out u) (fun p ↦ p.2.2.1)⟩

theorem liftACartans [h : Fact (LocalData.ACartansOn D)] :
    Fact (LocalData.ACartansOn (verified D)) :=
  ⟨fun u e ↦ e.elim (h.out u) (fun p ↦ p.2.2.2.1)⟩

theorem liftVogan [h : Fact (LocalData.VoganOn D)] :
    Fact (LocalData.VoganOn (verified D)) :=
  ⟨fun u e ↦ e.elim (h.out u) (fun p ↦ p.2.2.2.2)⟩

theorem liftLinearModels [h : Fact (LocalData.LinearModelsOn D)] :
    Fact (LocalData.LinearModelsOn (verified D)) :=
  ⟨fun u e ↦ e.elim (h.out u) id⟩

theorem liftTopCells [h : Fact (LocalData.TopCellsOn D)] :
    Fact (LocalData.TopCellsOn (verified D)) :=
  ⟨fun u e ↦ e.elim (h.out u) (fun p ↦ p.2.2.2.2)⟩

theorem liftLands [h : Fact (LocalData.LandsOn D)] :
    Fact (LocalData.LandsOn (verified D)) :=
  ⟨fun u e ↦ e.elim (h.out u) (fun p ↦ p.1)⟩

theorem liftBarbasch [h : Fact (LocalData.BarbaschOn D)] :
    Fact (LocalData.BarbaschOn (verified D)) :=
  ⟨fun u e ↦ e.elim (h.out u) (fun p ↦ p.2)⟩

end BMSZ.Theory.TypeAPacket
