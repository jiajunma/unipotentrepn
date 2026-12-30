import CombUnipotent.Theory.CentralInvariant
import CombUnipotent.Theory.CentralPfaffian
import CombUnipotent.Theory.JAMSGroupDuflo

/-! # The two-sided ideal of a half-neutral point -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen TypeAPacket

namespace Central

/-- Harish-Chandra coordinates before an orientation is chosen. -/
structure Parameters (D : LocalData) (S : Stage) where
  /-- Coordinates on the actual defining space, independent of the central parameter. -/
  presentation : S.R ≃ₐ[ℂ] Paper.JAMS.Family.GroupUEA S.toClassicalGroup
  F : Extension S.R S.Z
  input : ∀ z, (F.inv z).val = S.center.incl z
  χ : Character S.R
  eval : ∀ z, χ (F.inv z) = S.center.character S.rows z
  coordinate : χ F.w ^ 2 =
    if (S.sig.kind = .D ∨ S.sig.kind = .Dstar) ∧ S.rows ≠ [] then
      Pfaffian.value S.rows ^ 2 else 0

variable {D : LocalData} {S : Stage}

namespace Parameters
variable (P : Parameters D S)

theorem split (hd : S.sig.kind = .D ∨ S.sig.kind = .Dstar → S.rows.sum % 2 = 0) :
    P.χ P.F.w ≠ 0 ↔
      (S.sig.kind = .D ∨ S.sig.kind = .Dstar) ∧ S.rows ≠ [] ∧ goodRows S.rows .D = [] := by
  have h := P.coordinate
  split_ifs at h with h'
  · rw [← (Pfaffian.good_empty _ (hd h'.1)),and_iff_right h'.1,and_iff_right h'.2]
    simpa using not_congr (show P.χ P.F.w ^ 2 = 0 ↔ Pfaffian.value S.rows ^ 2 = 0 by rw [h])
  · have h0 : P.χ P.F.w = 0 := by simpa using h
    exact iff_of_false (not_not_intro h0) fun k ↦ h' ⟨k.1,k.2.1⟩

include P in
theorem duflo : Duflo S.R :=
  Paper.JAMS.Family.group_duflo S.toClassicalGroup P.presentation

def left := maximal P.duflo P.χ
def right := maximal P.duflo (P.F.other P.χ)
def ideal := P.F.core P.duflo P.χ

theorem left_max : IsCoatom P.left := (maximal_spec P.duflo P.χ).1
theorem right_max : IsCoatom P.right := (maximal_spec P.duflo _).1

theorem equal (he : P.χ P.F.w = 0) : P.ideal = P.left := P.F.singular P.duflo he

theorem different (he : P.χ P.F.w ≠ 0) : P.left ≠ P.right := P.F.distinct P.duflo he

theorem equation (I : TwoSidedIdeal S.R) {H : Type} [Group H] (A : P.F.Action H) :
    Maximal (A.Admissible P.χ) I ↔ I = P.left ⊓ P.right :=
  A.maximal_iff P.duflo P.χ I

theorem central (z : S.Z) :
    S.center.incl z - algebraMap ℂ S.R (S.center.character S.rows z) ∈ P.ideal := by
  rw [← P.input,← P.eval]
  exact P.F.contains P.duflo P.χ z

end Parameters
end Central

end BMSZ.Theory
