import CombUnipotent.Analysis.OpenCellCompactWalPlane

/-! # The positive plane is stable under the real structure -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Compact.Wallach
open MeasureTheory Filter Topology Real RootDensity ClassicalSpace Polar Polar.Lie
open BMSZ.Analysis.Positive.ClassicalRoots
open scoped Classical Matrix Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  (H : Seed C R) (hn : M.Native)

local notation "I" => Fin (Module.finrank ℂ V)

omit [FiniteDimensional ℂ V] in
theorem positive_basis {i} (h : 0 < test H i) : H.D.b i ∈ plus H := by
  exact ⟨_,(projector_basis H i).trans (by simp [selection,h])⟩

omit [FiniteDimensional ℂ V] in
theorem positive_coeff {x : V} (hx : x ∈ plus H) (i : I) (hi : test H i ≤ 0) :
    H.D.b.coord i x = 0 := by
  suffices (H.D.b.coord i).comp (projector H) = 0 by
    rw [← (idemp H).map_id x hx]
    exact LinearMap.congr_fun this x
  apply H.D.b.ext
  intro j
  by_cases hj : i=j
  · subst j
    simp [projector_basis,selection,hi.not_gt]
  simp [projector_basis,hj]

omit [FiniteDimensional ℂ V] in
theorem of_positive (x : V)
    (h : ∀ i, test H i ≤ 0 → H.D.b.coord i x = 0) : x ∈ plus H := by
  rw [← H.D.b.sum_repr x]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : 0 < test H i
  · exact Submodule.smul_mem _ _ (positive_basis H hi)
  · rw [← Module.Basis.coord_apply,h i (le_of_not_gt hi),zero_smul]
    exact Submodule.zero_mem _

omit [FiniteDimensional ℂ V] in
theorem eigen {x : V} (hx : x ∈ plus H) :
    H.scale (fun _ ↦ 1) x = (exp 1 : ℂ) • x := by
  rw [← H.D.b.sum_repr x,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : 0 < test H i
  · have h : test H i = 1 := by
      unfold test signs at hi ⊢
      rcases hᵢ : H.spectrum.enum i with ⟨j,k,(_|_)⟩|j <;>
        norm_num [Weights.axis,Weights.pm,hᵢ] at hi
      norm_num [Weights.axis,Weights.pm]
    rw [map_smul,H.scale_basis,show H.weight (fun _ ↦ 1) i = exp 1 from congrArg exp h,smul_comm]
  · rw [← Module.Basis.coord_apply,positive_coeff H hx _ (le_of_not_gt hi),zero_smul,
      map_zero,smul_zero]

omit [FiniteDimensional ℂ V] in
theorem of_eigen (x : V) (h : H.scale (fun _ ↦ 1) x = (exp 1 : ℂ) • x) : x ∈ plus H := by
  apply of_positive
  intro i hi
  have he : (H.D.b.coord i).comp (H.scale (fun _ ↦ 1)) =
      (exp (test H i) : ℂ) • H.D.b.coord i := by
    apply H.D.b.ext
    intro j
    by_cases hj : i=j
    · subst j
      simp [H.scale_basis,test,signs,Seed.weight]
    simp [H.scale_basis,hj]
  have ha := LinearMap.congr_fun he x
  rw [LinearMap.comp_apply,h,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul] at ha
  by_contra hn
  exact (show test H i < 1 from lt_of_le_of_lt hi zero_lt_one).ne
    (Real.exp_injective (Complex.ofReal_injective (mul_right_cancel₀ hn ha).symm))

end BMSZ.Analysis.OpenCell.Compact.Wallach
