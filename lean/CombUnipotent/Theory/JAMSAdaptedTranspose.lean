import CombUnipotent.Theory.JAMSAdaptedForm
import CombUnipotent.Theory.JAMSReflectedSigns

/-! # Symmetry and skew symmetry in the specified antidiagonal entries -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped Classical

theorem gram_transpose_sign {f : Family} {n : ℕ} (hc : classicalSize f n) (i j : Fin n) :
    f.gram n j i = (if f = .symplectic then (-1 : ℂ) else 1) * f.gram n i j := by
  rw [gram_entry, gram_entry]
  by_cases h : j = i.rev
  · subst j
    rcases hc with rfl | ⟨rfl, hn⟩
    · simp [orthogonal_sign]
    · simp [symplectic_sign hn]
  · have h' : i ≠ j.rev := by
      intro he
      apply h
      rw [he, Fin.rev_rev]
    simp [h, h']

end BMSZ.Theory.Paper.JAMS.Family
