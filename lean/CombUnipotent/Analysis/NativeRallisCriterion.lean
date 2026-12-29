import CombUnipotent.Analysis.NativeRallisNonzero
import CombUnipotent.Analysis.NativeRallisSupport

/-! # The character input on the one doubled group -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity
open OscillatorChoice.Rallis Family Family.SiegelFactors CW.Images
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  (Z : Rows s xs q A U R)

/-- Pairwise equivalence is the only remaining character question here. -/
theorem support_iff_distinct :
    LocalAssumptions Z.support ↔
      (∀ i, (Z.upper i).Howe) ∧
      (∀ (hc : s = .Cstar) (j : Lower xs), 0 < (LowerFamily.group j).sig.dim →
        (Z.lowerPair hc j).Howe) ∧ Ordinary.Hecke.Distinct R := by
  rw [Z.support_iff,Ordinary.Hecke.independence_iff_distinct]

theorem of_distinct (hu : ∀ i, (Z.upper i).Howe)
    (hl : ∀ (hc : s = .Cstar) (j : Lower xs), 0 < (LowerFamily.group j).sig.dim →
      (Z.lowerPair hc j).Howe) (hd : Ordinary.Hecke.Distinct R) :
    letI := Z.support_iff_distinct.mpr ⟨hu,hl,hd⟩
    Z.normalizedProblem.Rallis ∧ ∀ hc : s = .Cstar,
      Strict Z.normalizedProblem (LowerFamily.Z Z.normalizedProblem hc) := by
  have := Z.support_iff_distinct.mpr ⟨hu,hl,hd⟩
  exact ⟨Z.decomposition,Z.strict⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows
