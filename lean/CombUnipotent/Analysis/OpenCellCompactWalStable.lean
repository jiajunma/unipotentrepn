import CombUnipotent.Analysis.OpenCellCompactWalNull

/-! # Stability of the positive plane under the whole minimal triangular group -/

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
theorem negative (t : Coord R.rank) (i : I) : signs H (-t) i = - signs H t i := by
  unfold signs
  rcases H.spectrum.enum i with ⟨a,b,(_|_)⟩|k <;> simp [Weights.axis,Weights.pm]

theorem off_diagonal (g : G) (hg : g ∈ (Native.axis M H hn).N)
    {i j : I} (hi : test H i ≤ 0) (hj : 0 < test H j) :
    entries M H g i j = 0 := by
  let a := Native.axis M H hn
  have hij : i ≠ j := fun h ↦ hj.not_ge (h ▸ hi)
  have hc : Continuous (fun x : G ↦ ‖entries M H x i j‖) :=
    (((continuous_apply j).comp ((continuous_apply i).comp (continuous M H hn)))).norm
  have hz : Tendsto (fun s ↦ ‖entries M H (a.flow s g) i j‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,map_one,Matrix.one_apply,hij,ite_false,norm_zero] using
      (hc.tendsto 1).comp (a.limit hg)
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto hz ((eventually_ge_atTop 0).mono (fun s hs ↦ ?_))
  obtain ⟨hi',hj'⟩ := ordered_entry H hi hj s hs
  rw [Axis.flow,← a.neg,map_mul,map_mul]
  change ‖entries M H g i j‖ ≤
    ‖(entries M H (H.radial M (-(s • height R))) * entries M H g *
      entries M H (H.radial M (s • height R))) i j‖
  rw [entries_torus,entries_torus]
  simp only [axial,diagonal,Matrix.mul_diagonal,Matrix.diagonal_mul,Function.comp_apply,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),negative]
  exact le_trans (le_mul_of_one_le_left (norm_nonneg _)
    (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hi')))
    (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr hj'))

theorem preserve (b : (Native.axis M H hn).B) (x : V) (hx : x ∈ plus H) :
    op M b x ∈ plus H := by
  obtain ⟨g,hg,t,he⟩ := (Native.axis M H hn).read b.prop
  rw [← he,map_mul,mul_apply_eq_comp]
  change op M g (op M (H.radial M t) x) ∈ _
  rw [Lie.Basis.op_radial]
  have hy := scaled H hx t
  apply of_positive
  intro i hi
  rw [← H.D.b.sum_repr (H.scale t x),map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : 0 < test H j
  · rw [map_smul,map_smul]
    have hz : H.D.b.coord i (op M g (H.D.b j)) = 0 := by
      have h₀ := off_diagonal M H hn g hg hi hj
      change LinearMap.toMatrix H.D.b H.D.b (op M g) i j = 0 at h₀
      rwa [LinearMap.toMatrix_apply,← Module.Basis.coord_apply] at h₀
    rw [hz,smul_zero]
  rw [← Module.Basis.coord_apply,positive_coeff H hy _ (le_of_not_gt hj),zero_smul,
    map_zero,map_zero]

end BMSZ.Analysis.OpenCell.Compact.Wallach
