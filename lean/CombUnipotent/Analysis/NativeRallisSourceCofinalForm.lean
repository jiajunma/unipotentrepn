import CombUnipotent.Analysis.NativeRallisSourceIncrease
import CombUnipotent.Analysis.NativeRallisSourceCofinal

/-! # Cofinality once one controlled Hilbert norm is available -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
variable {A : ClassicalGroup} {d : A.CoverData} {E : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {π : A.G →* (E →L[ℂ] E)}

theorem cofinal_form (a : CasselmanWallach d π)
    (p : BMSZ.Howe.Scale.Controlled π) (hp : HasForm p.p) (hi : ∀ x, p.p x = 0 → x = 0)
    (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ r : BMSZ.Howe.Scale.Controlled π, HasForm r.p ∧
      ∃ C : ℝ, 0 < C ∧ ∀ x, q x ≤ C * r.p x := by
  have := BMSZ.Analysis.SectionTen.Moment.separating (X := E)
  refine cofinal (P := fun p ↦ HasForm p.p) a ?_ p hp hi q hq
  intro D hd t ht
  have h (i) : HasForm (first t.p D i) := by
    cases i with
    | none => exact ht
    | some i => exact ht.comp (D i).toLinearMap
  obtain ⟨r,hr,hb⟩ := HasForm.sum h
  obtain ⟨w,he,hw⟩ := increase (coordinates d) a.strong hd t r hb
  exact ⟨w,show HasForm w.p from he.symm ▸ hr,hw⟩

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
