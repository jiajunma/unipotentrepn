import CombUnipotent.Theory.JAMSGroupVelocities

/-! # Velocities under conjugation in a real matrix algebra -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ BMSZ.Analysis BMSZ.Analysis.OpenCell.Compact BMSZ.Theory.GoodOscillator
open Filter Topology

theorem matrix_conjugate_velocity {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing
    M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) {c : ℝ → G} (hc : Direction c) {x :
    M} (hx : HasDerivAt (T ∘ c) x 0) (g : G) :
    HasDerivAt (fun t ↦ T (g * c t * g⁻¹)) (T g * x * T g⁻¹) 0 := by
  simpa only [Function.comp_def, map_mul] using (hx.const_mul (T g)).mul_const (T g⁻¹)

theorem matrix_adjoint_ambient {G : Type} [Group G] [TopologicalSpace G] {M : Type} [NormedRing M]
    [NormedAlgebra ℝ M] [FiniteDimensional ℝ M] (T : G →* M) {c : ℝ → G} (hc : Direction c) {x : M}
    (hx : HasDerivAt (T ∘ c) x 0) (y : M) :
    HasDerivAt (fun t ↦ T (c t) * y * T ((c t)⁻¹)) (x * y - y * x) 0 := by
  have hi (t : ℝ) : c (-t) = (c t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hc.add, neg_add_cancel, hc.zero]
  have h := hx.scomp_of_eq (0 : ℝ) (hasDerivAt_id' (0 : ℝ)).neg (by simp)
  have he := (hx.mul_const y).mul h
  simp only [Function.comp_def, Pi.neg_apply, hi, neg_zero, neg_one_smul, hc.zero,
    map_one, mul_one, one_mul, mul_neg, ← sub_eq_add_neg] at he
  exact he

end BMSZ.Theory.Paper.JAMS.Family
