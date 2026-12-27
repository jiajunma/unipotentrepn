import CombUnipotent.Theory.TypeAPacketReduction
import CombUnipotent.Theory.TypeAPacketSegments

/-! # Reusing proved instances of the type A hypotheses -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

/-- The class data already proved for this counting problem. -/
def Checked (P : A.Problem) : Prop :=
  P.OnModel A.Model.Translation ∧ P.OnModel A.Model.Filtration ∧
  P.OnModel A.Model.FamiliesA ∧ P.Cartans ∧
    match P with
    | .linear L => L.Vogan
    | .unitary (xs := xs) (cv := cv) M => TypeA.Good cv xs → M.TopCells

/-- Close only the three type A registers under facts with proofs.
All other registers are unchanged. -/
def verified (D : LocalData) : LocalData := { D with
  typeA := D.typeA ∪ {P | Checked P}
  reductions := D.reductions ∪ {J | J.Lands ∧ J.Barbasch}
  linearFamilies := fun L ↦ D.linearFamilies L ∪ {F | F.Models} }

variable {D : LocalData}

/-- This is a theorem on the original local assumptions. -/
instance verifiedAssumptions [h : LocalAssumptions D] : LocalAssumptions (verified D) where
  __ := h
  aTranslation P hp := hp.elim (h.aTranslation P) fun p ↦ p.1
  aFiltration P hp := hp.elim (h.aFiltration P) fun p ↦ p.2.1
  aFamilies P hp := hp.elim (h.aFamilies P) fun p ↦ p.2.2.1
  aCartans P hp := hp.elim (h.aCartans P) fun p ↦ p.2.2.2.1
  vogan L hl := hl.elim (h.vogan L) fun p ↦ p.2.2.2.2
  topCells P hp := hp.elim (h.topCells P) fun p ↦ p.2.2.2.2
  linearModels F hf := hf.elim (h.linearModels F) id
  lands J hj := hj.elim (h.lands J) fun p ↦ p.1
  barbasch J hj := hj.elim (h.barbasch J) fun p ↦ p.2

end BMSZ.Theory.TypeAPacket
