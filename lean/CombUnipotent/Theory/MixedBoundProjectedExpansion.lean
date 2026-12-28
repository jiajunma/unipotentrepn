import CombUnipotent.Theory.MixedBoundProjectedLinear

/-! # Passage to an ordinary finite coordinate ideal -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule
open MvPolynomial

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R)
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds.Weak
variable {s : ℕ} (b : Basis (Fin s) ℂ (Module.End ℂ B.V))


theorem expanded_variable (a : Coordinate B.V) :
    observed B I (rename b.coord (expansion b (X a))) = observed B I (X a) := by
  simp only [expansion,aeval_X,map_sum,rename_X,
    ← MvPolynomial.smul_eq_C_mul,map_smul,observed_variable]
  have h := congrArg (fun t ↦ principal B I 1 (generator B t)) (b.sum_dual_apply_smul_coord a)
  simpa only [map_sum,map_smul] using h

theorem expanded_observation (p : Poly B.V) :
    observed B I (rename b.coord (expansion b p)) = observed B I p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [expansion]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq,map_add]
  | mul_X p a hp =>
    conv_lhs => rw [map_mul,map_mul,mul_comm,observed_mul,hp,← observed_mul,
      mul_comm,observed_mul,expanded_variable,← observed_mul]

theorem extension (z : Fin s → ℂ) (h : z ∈ zeroLocus ℂ (equations B I b.coord)) :
    (fun a ↦ a (∑ i, z i • b i)) ∈ zeroes B I := by
  intro p hp
  change ev (∑ i, z i • b i) p = 0
  rw [← expansion_eval]
  exact mem_zeroLocus_iff.mp h (expansion b p)
    ((equations_iff B I _ _).mpr ((expanded_observation B I b p).trans hp))

end BMSZ.Theory.MixedBound
