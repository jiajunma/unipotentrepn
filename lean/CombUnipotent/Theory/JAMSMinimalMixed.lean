import CombUnipotent.Theory.JAMSMinimalVelocities
import CombUnipotent.Theory.JAMSMinimalWeights

/-! # The signed real and imaginary families -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS
open BMSZ BMSZ.Theory BMSZ.Analysis BMSZ.Orbit BMSZ.Theory.InducedUnitary
open BMSZ.Theory.Paper.JAMS BMSZ.Theory.Paper.JAMS.Quadratic
open BMSZ.Theory.Paper.JAMS.RankTwo BMSZ.Theory.Paper.JAMS.Minimal
open BMSZ.Theory.Paper.JAMS.PolarPath
open scoped Real ComplexConjugate
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant BMSZ.UnitaryFock.Opposition
open scoped Matrix.Norms.Operator
open BMSZ.Theory.Paper.JAMS.Family
open MeasureTheory Filter Topology
open BMSZ.Theory.UnitaryLift
open scoped Matrix
open BMSZ.Theory.Paper.JAMS.Highest

theorem minimal_family_lines {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (hd : Differentiates unitaryMatrix X d)
    [MeasurableSpace (Unitary cv z)] [BorelSpace (Unitary cv z)] (μ : Measure (Unitary cv z))
    [μ.IsHaarMeasure] {p q : ℕ} {a : Fin p → Fin (z.1+z.2)} {b : Fin q → Fin (z.1+z.2)} (hm : ∀ i j
    u, formSkew (cv,z) (mixedVelocity cv z (a i) (b j) u)) (k : ℕ) :
    ∃ w : Unitary cv z → ℝ, Continuous w ∧ (∀ x, 0 < w x) ∧ (∀ r : ℝ, 0 < r → IsCompact {x | r ≤
      w x}) ∧ Integrable (fun x ↦ w x ^ 2 * BMSZ.Theory.Paper.JAMS.height unitaryMatrix x ^
      (2*k)) μ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ l, MassLine X w C (signedAction X d ((fun l : Fin p × Fin q
      × Bool ↦ mixedVelocity cv z (a l.1) (b l.2.1) (if l.2.2 then Complex.I else 1)) l)) := by
  exact minimal_finite_weight (X := X) (d := d) μ (fun l : Fin p × Fin q × Bool ↦ mixedVelocity cv z (a l.1) (b l.2.1) (if l.2.2 then Complex.I else 1))
    (minimal_both_skew hm) (fun A h hc he ↦ minimal_velocity_flow hd A h hc he) k

theorem minimal_imaginary_action {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (i j : Fin (z.1+z.2)) :
    signedAction X d (mixedVelocity cv z i j Complex.I) = Complex.I • (d (generator i j) - d
      (generator j i)) := by
  rw [minimal_velocity_action, minimal_velocity_imaginary]

theorem minimal_mixed_skew {cv : Bool} {z : Signs} (i j : Fin (z.1+z.2)) (u : ℂ) (h :
    Covariant.sign (finSumFinEquiv.symm (i) : Fin z.1 ⊕ Fin z.2) = -Covariant.sign
    (finSumFinEquiv.symm (j) : Fin z.1 ⊕ Fin z.2)) :
    formSkew (cv,z) (mixedVelocity cv z i j u) := by
  unfold formSkew
  rw [minimal_velocity_star]
  have h' : Covariant.sign (finSumFinEquiv.symm (j) : Fin z.1 ⊕ Fin z.2) = -Covariant.sign (finSumFinEquiv.symm (i) : Fin z.1 ⊕ Fin z.2) := by rw [h, neg_neg]
  exact minimal_velocity_metric (finSumFinEquiv.symm i : Fin z.1 ⊕ Fin z.2) (finSumFinEquiv.symm j : Fin z.1 ⊕ Fin z.2) Covariant.sign u
    (minimal_opposite_single _ _ _ h) (minimal_opposite_single _ _ _ h')

theorem minimal_real_action {cv : Bool} {z : Signs} {X : Action (Unitary cv z)} {d :
    Family.linear.U (z.1 + z.2) →ₐ[ℂ] Module.End ℂ X.V} (i j : Fin (z.1+z.2)) :
    signedAction X d (mixedVelocity cv z i j 1) = d (generator i j) + d (generator j i) := by
  rw [minimal_velocity_action, minimal_velocity_real]

end BMSZ.Theory.Paper.JAMS
