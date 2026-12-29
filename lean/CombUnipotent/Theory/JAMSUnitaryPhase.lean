import CombUnipotent.Theory.JAMSUnitaryDirections
import CombUnipotent.Theory.JAMSRealPaths
import CombUnipotent.Analytic.DeterminantCharacter

/-! # The determinant phase on a real one-parameter subgroup of either unitary group -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Theory BMSZ.Analysis
open scoped ComplexConjugate Matrix.Norms.Operator
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Covariant.Signature
open BMSZ.UnitaryFock.Opposition

theorem trace_phase_square {g : GroupLabel} (A : Sq g) (t : ℝ) :
    ((realUnitExp (t • (A.trace / 2))).val)^2 = (realUnitExp (t • A)).val.det := by
  change (NormedSpace.exp (t • (A.trace / 2)) : ℂ) ^ 2 =
    (NormedSpace.exp (t • A) : Sq g).det
  rw [BMSZ.Counting.Analytic.matrix_det_exp, ← Complex.exp_eq_exp_ℂ, pow_two,
    ← Complex.exp_add, Matrix.trace_smul]
  apply congrArg Complex.exp
  rw [← smul_add]
  exact congrArg (fun z : ℂ => t • z) (by ring)

theorem unit_phase_coordinate {g : GroupLabel} (A : Sq g) (t : ℝ) :
    Signature.Phase g (realUnitExp (t • A)).val (realUnitExp (t • phaseSlope g A)).val := by
  cases h : g.1
  · simp only [Signature.Phase, phaseSlope, h, Bool.false_eq_true, ite_false, smul_zero,
      real_exp_zero, Units.val_one]
  · simp only [Signature.Phase, phaseSlope, h, eq_self_iff_true, ite_true]
    change (NormedSpace.exp (t • (A.trace / 2))) ^ 2 = (NormedSpace.exp (t • A)).det
    rw [BMSZ.Counting.Analytic.matrix_det_exp, ← Complex.exp_eq_exp_ℂ, pow_two,
      ← Complex.exp_add, Matrix.trace_smul, ← smul_add,
      show A.trace / 2 + A.trace / 2 = A.trace by ring]

theorem lift_unitary_path {g : GroupLabel} {p : ℝ → (Sq g)ˣ} {q : ℝ → ℂˣ} (hp :
    OpenCell.Compact.Direction p) (hq : OpenCell.Compact.Direction q) (hu : ∀ t, Signature.Unitary
    g (p t).val) (hz : ∀ t, Signature.Phase g (p t).val (q t).val) :
    ∃ c : ℝ → ↥(Signature.group g), OpenCell.Compact.Direction c ∧ (∀ t, Signature.projection g
      (c t) = (p t).val) ∧ (∀ t, Signature.scalar g (c t) = (q t).val) := by
  let c : ℝ → ↥(Signature.group g) := fun t => ⟨(p t, q t), hu t, hz t⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · refine { cont := ?_, zero := ?_, add := ?_ }
    · exact (hp.cont.prodMk hq.cont).subtype_mk fun t => ⟨hu t, hz t⟩
    · exact Subtype.ext (Prod.ext hp.zero hq.zero)
    · intro s t
      exact Subtype.ext (Prod.ext (hp.add s t) (hq.add s t))
  · intro t
    rfl
  · intro t
    rfl

end BMSZ.Theory.Paper.JAMS.Family
