import CombUnipotent.LeviExtension.PencilLimitOrbit
import CombUnipotent.Analysis.IntegralMarkOrbitClassification
import CombUnipotent.Analysis.IntegralMarkOrbitDiagram
import CombUnipotent.Analysis.IntegralSplit

/-! # Quaternionicity gives both parity conditions -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Levi BMSZ.Orbit.Eigenflag
open BMSZ.Orbit.SYD BMSZ.Analysis BMSZ.ClassicalSpace.PolarOrbit
open DualPart (momentDescent)
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {T : End ℂ V} {D : ILS} {ξ : Kind} {Y : SYD}
    {xs : DualPart} {j : ℕ} {c : Signs}

/-- Quaternionicity gives both parity conditions. -/
theorem pencil_slice_test {q : Signs} (h : BMSZ.Analysis.SectionTen.Setup ξ xs q) : quaternionic ξ → xs.sum % 2 = 0 ∧ (q.1 + q.2) % 2 = 0 := by
  intro hq
  refine ⟨h.star_even hq, ?_⟩
  have hpar := (BMSZ.Analysis.SectionTen.valid_iff.mp h.src).2
  cases ξ <;> simp [quaternionic, Kind.dual] at hq hpar ⊢ <;>
    first
    | exact hpar
    | exact False.elim hq

end BMSZ.Theory.LeviExtension.Effective
