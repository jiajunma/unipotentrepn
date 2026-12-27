import CombUnipotent.Analysis.OpenCellCompactWalLimit

/-! # Comparing the absolute logarithmic masses in Iwasawa and Cartan coordinates -/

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

theorem mass_bound (h : Matched C R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ b : (Native.axis M H hn).B, ∀ t : Coord R.rank,
      ∀ k l : M.compact, (b:G) = (k:G) * H.radial M t * l →
        BMSZ.Analysis.mass ((Native.axis M H hn).H b) ≤ L + BMSZ.Analysis.mass t := by
  obtain ⟨C,hC,hbound⟩ := uniform _ ((hn.compact R h.fits).image (continuous M H hn))
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hm : 0 < (R.copies : ℝ) := by
    rw [R.copies_eq]
    cases R.kind <;> norm_num [Kind.mult]
  refine ⟨Real.log C / R.copies,div_nonneg (Real.log_nonneg hC) hm.le,fun b t k l he ↦ ?_⟩
  let a := Native.axis M H hn
  specialize hbound _ (Set.mem_image_of_mem _ k.prop) _ (Set.mem_image_of_mem _ (M.compact.inv_mem k.prop))
    _ (Set.mem_image_of_mem _ l.prop) (by rw [← map_mul,mul_inv_cancel,map_one])
    (signs H t) (signs H (a.H b))
  rw [← entries_torus M H,← map_mul,← map_mul,← he,compressed M H hn,
    det_compress,all_signs,all_signs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hbound
  have hu := Real.log_le_log (exp_pos _) hbound
  rw [Real.log_exp,Real.log_mul hc.ne' (exp_pos _).ne',Real.log_exp] at hu
  rw [← mul_le_mul_iff_right₀ hm,mul_add,mul_div_cancel₀ _ hm.ne']
  exact hu

end BMSZ.Analysis.OpenCell.Compact.Wallach
