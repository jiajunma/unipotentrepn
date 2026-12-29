import CombUnipotent.Theory.JAMSCompact
import CombUnipotent.Theory.JAMSScalarPaths
import CombUnipotent.Theory.JAMSScalarPathsProofs
import Mathlib.Analysis.CStarAlgebra.Basic

/-! # Reduction of both linear rows in ranks zero and one to compact actions -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.SplitCenter

open Matrix Orbit UnitaryLift

theorem rank_zero {R : Type} [Ring R] [TopologicalSpace R] {n : ℕ}
    {m : GL (Fin 0) R → Mat n} {xs : DualPart} {X : Action (GL (Fin 0) R)}
    (h : SpecialA m xs X) : Unitarizable X := by
  refine specialA_compact_image h (1 : Unit →* GL (Fin 0) R) continuous_const ?_
  intro g
  exact ⟨(), congrArg X.act (Units.ext (Matrix.ext fun i ↦ Fin.elim0 i))⟩

/-- Scalar inclusion of the norm-one subgroup. At real rank one this includes
both connected components of the general linear group modulo positive scalars. -/
def phase (R : Type) [Ring R] [StarRing R] : _root_.unitary R →* GL (Fin 1) R :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp _root_.Unitary.toUnits

theorem phase_continuous (R : Type) [Ring R] [StarRing R] [TopologicalSpace R]
    [ContinuousStar R] : Continuous (phase R) := by
  have hc : Continuous fun u : _root_.unitary R ↦ (u : R) := continuous_subtypeVal
  exact Units.continuous_iff.mpr ⟨(scalar_continuous (n := 1)).comp hc,
    (scalar_continuous (n := 1)).comp hc.star⟩

/-- The same polar factorization applies to a quaternion and a real number.
The positive factor multiplies on the left. -/
theorem polar {R : Type} [NormedRing R] [Nontrivial R] [NormedAlgebra ℝ R] [StarRing R]
    (hn : ∀ a : R, ‖a‖ = 1 → a ∈ _root_.unitary R) (g : GL (Fin 1) R) :
    ∃ (r : ℝ) (u : _root_.unitary R), 0 < r ∧
      g.val = Matrix.scalar (Fin 1) (algebraMap ℝ R r) * (phase R u).val := by
  let a := g.val 0 0
  have hg : g.val = Matrix.scalar (Fin 1) a := single_matrix _
  have ha : a ≠ 0 := fun h ↦ g.ne_zero (by rw [hg, h, map_zero])
  have hp := norm_pos_iff.mpr ha
  have hu : ‖‖a‖⁻¹ • a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
  refine ⟨‖a‖, ⟨_, hn _ hu⟩, hp, ?_⟩
  change g.val = Matrix.scalar (Fin 1) (algebraMap ℝ R ‖a‖) *
    Matrix.scalar (Fin 1) (‖a‖⁻¹ • a)
  rw [← map_mul, ← Algebra.smul_def, smul_inv_smul₀ hp.ne', hg]

theorem rank_one {R : Type} [NormedRing R] [Nontrivial R] [NormedAlgebra ℝ R]
    [StarRing R] [ContinuousStar R] [CompactSpace (_root_.unitary R)]
    {n : ℕ} {m : GL (Fin 1) R → Mat n} {xs : DualPart} {X : Action (GL (Fin 1) R)}
    (h : SpecialA m xs X) (hn : ∀ a : R, ‖a‖ = 1 → a ∈ _root_.unitary R)
    (hc : ∀ (r : ℝ), 0 < r → ∀ g : GL (Fin 1) R,
      g.val = Matrix.scalar (Fin 1) (algebraMap ℝ R r) → X.act g = 1) :
    Unitarizable X := by
  refine specialA_compact_image h (phase R) (phase_continuous R) ?_
  intro g
  obtain ⟨r, u, hr, hg⟩ := polar hn g
  have hscalar : (g * (phase R u)⁻¹).val = Matrix.scalar (Fin 1) (algebraMap ℝ R r) := by
    rw [Units.val_mul, hg, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  refine ⟨u, ?_⟩
  calc
    X.act g = X.act ((g * (phase R u)⁻¹) * phase R u) := by rw [mul_assoc, inv_mul_cancel, mul_one]
    _ = X.act (phase R u) := by rw [map_mul, hc r hr _ hscalar, one_mul]

end BMSZ.Theory.Paper.JAMS.SplitCenter
