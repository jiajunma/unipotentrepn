import CombUnipotent.Theory.JAMSSignatureSizes
import CombUnipotent.Theory.JAMSStarFormProofs
import CombUnipotent.Analysis.IntegralTenSumSignature
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # The exact dimension and transpose law of the classical Gram matrix -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.Paper.JAMS.AdjointSpace
open scoped Classical

theorem gram_nondegenerate {f : Family} {n : ℕ} (hc : classicalSize f n) :
    (f.gram n).toBilin'.Nondegenerate := by
  have hf : f ≠ .linear := by
    intro h
    subst f
    rcases hc with h | h
    · simp at h
    · simp at h
  apply Matrix.Nondegenerate.toBilin'
  apply Matrix.Nondegenerate.of_det_ne_zero
  intro h
  have hdet := congrArg Matrix.det (gram_unit f hf n)
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at hdet
  exact zero_ne_one hdet

theorem defining_column_rank (s : Signature) :
    Module.finrank ℂ (Fin s.dim → ℂ) = Module.finrank ℂ (standardGroup s).V := by
  rw [(standardGroup s).rank, standardGroup_sig]
  simp

theorem defining_form_sign (s : Signature) :
    (standardGroup s).space.ε = if family s.kind = .symplectic then (-1 : ℂ) else 1 := by
  rw [(standardGroup s).native.matched.eps, standardGroup_sig]
  cases h : s.kind <;>
    simp [Polar.Lie.sign, Polar.Lie.diagonal, BMSZ.Theory.Paper.JAMS.family, h]

end BMSZ.Theory.Paper.JAMS.Family
