import CombUnipotent.Theory.JAMSUnitaryPhase
import CombUnipotent.Theory.JAMSUnitaryForms
import CombUnipotent.Theory.JAMSPacket
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # The skew imaginary part and the actual projection on complex columns -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition
open BMSZ.Orbit BMSZ.Theory.Paper.JAMS

theorem skew_imaginary_part {g : GroupLabel} (A : Sq g) :
    formSkew g ((-Complex.I/2 : ℂ) • (A + formAdjoint g A)) := by
  apply (skew_iff_adjoint (g := g) _).mpr
  have h2 : conj (2 : ℂ) = 2 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
  have hc : conj (-Complex.I / 2) = -(-Complex.I / 2) := by
    rw [map_div₀, map_neg, Complex.conj_I, h2, ← neg_div]
  rw [signature_adjoint_smul, signature_adjoint_add,
    signature_adjoint_involutive, hc, neg_smul, add_comm (formAdjoint g A) A]

theorem unitary_projection_columns {cv : Bool} {s : Signs} (x : Unitary cv s) :
    unitaryMatrix x = Matrix.reindexLinearEquiv ℝ ℂ finSumFinEquiv finSumFinEquiv
      (Signature.projection (cv,s) x) := by rfl

end BMSZ.Theory.Paper.JAMS.Family
