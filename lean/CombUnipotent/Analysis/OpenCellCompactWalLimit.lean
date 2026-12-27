import CombUnipotent.Analysis.OpenCellCompactWalEntries

/-! # Compressed determinants are constant along the contracting flow -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Compact.Wallach
open MeasureTheory Filter Topology Real RootDensity ClassicalSpace Polar Polar.Lie
open BMSZ.Analysis.Positive.ClassicalRoots
open scoped Classical Matrix Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  (H : Seed C R) (hn : M.Native)

variable [IsTopologicalGroup G]
local notation "I" => Fin (Module.finrank ℂ V)

omit [FiniteDimensional ℂ V] [IsTopologicalGroup G] in
theorem move_diagonal (g : G) (t) (u : I → ℝ) :
    compress (entries M H ((H.radial M t)⁻¹ * g * H.radial M t)) u =
      compress (entries M H g) u := by
  let a := H.radial M t
  have hd : entries M H a * diagonal u = diagonal u * entries M H a := by
    rw [show a = _ from rfl,entries_torus]
    unfold axial
    rw [diagonal_mul,diagonal_mul,mul_comm]
  have hu : entries M H a⁻¹ * entries M H a = 1 := by
    rw [← map_mul,inv_mul_cancel,map_one]
  have he :
      1 - diagonal u + entries M H (a⁻¹*g*a) * diagonal u =
      entries M H a⁻¹ * (1-diagonal u + entries M H g * diagonal u) * entries M H a := by
    rw [map_mul,map_mul,mul_add,mul_sub,mul_one,add_mul,sub_mul,hu,mul_assoc (entries M H a⁻¹) (diagonal u),
      ← hd,← mul_assoc _ (entries M H a),hu,one_mul]
    simp only [mul_assoc,hd]
  unfold compress
  rw [he,Matrix.det_mul,Matrix.det_mul,mul_right_comm _ _ (entries M H a).det,
    ← Matrix.det_mul,hu,Matrix.det_one,one_mul]

theorem compressed (b : (Native.axis M H hn).B) (u : I → ℝ) :
    compress (entries M H b) u =
      compress (axial (signs H ((Native.axis M H hn).H b))) u := by
  let a := Native.axis M H hn
  have hb : Tendsto (fun s ↦ a.flow s b) atTop (𝓝 (a.a (a.H b))) := by
    have he (s) : a.flow s b = a.flow s (a.tail b) * a.a (a.H b) := by
      rw [Axis.flow,Axis.flow,mul_assoc _ _ (a.a (a.H b)),(a.commute _ _).eq]
      simp only [← mul_assoc]
      rw [mul_assoc _ (a.tail b : G),a.tail_cancel]
    simp_rw [he]
    simpa only [one_mul] using (a.limit (a.tail b).prop).mul_const (a.a (a.H b))
  have hc : Continuous (fun g : G ↦ compress (entries M H g) u) := by
    exact (continuous_const.add ((continuous M H hn).mul continuous_const)).matrix_det
  rw [← entries_torus M H]
  have hz := (hc.tendsto _).comp hb
  change Tendsto (fun s ↦ compress (entries M H (a.flow s b)) u) atTop
      (𝓝 (compress (entries M H (a.a (a.H b))) u)) at hz
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hz
    (Eventually.of_forall fun s ↦ (move_diagonal M H b (s • height R) u).symm)

end BMSZ.Analysis.OpenCell.Compact.Wallach
