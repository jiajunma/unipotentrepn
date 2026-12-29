import CombUnipotent.Theory.JAMSAdaptedForm
import CombUnipotent.Theory.JAMSAdaptedTranspose
import CombUnipotent.Theory.JAMSMatrixFormSwap

/-! # The defining symmetry in the prescribed signature -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Analysis.RootDensity
open BMSZ.Analysis.SectionTen.InductionStep BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Theory.Paper.JAMS.AdjointSpace

theorem gram_signature_swap (s : Signature) :
    ∀ x y, ((family s.kind).gram s.dim).toBilin' y x = (standardGroup s).space.ε * ((family
      s.kind).gram s.dim).toBilin' x y := by
  rw [defining_form_sign s]
  exact matrix_form_swap ((family s.kind).gram s.dim)
    (fun i j => gram_transpose_sign (signature_classicalSize s) i j)

end BMSZ.Theory.Paper.JAMS.Family
