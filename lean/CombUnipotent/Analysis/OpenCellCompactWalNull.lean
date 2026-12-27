import CombUnipotent.Analysis.OpenCellCompactWalEigen

/-! # The null and reality conditions for the standard positive plane -/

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
theorem J_stable {x : V} (h : x ∈ plus H) : C.J x ∈ plus H := by
  apply of_eigen
  rw [← H.scale_real,eigen H h,map_smulₛₗ,Complex.conj_ofReal]

omit [FiniteDimensional ℂ V] in
theorem null {x y : V} (hx : x ∈ plus H) (hy : y ∈ plus H) : C.B x y = 0 := by
  have h := H.scale_isometry (fun _ ↦ 1) x y
  rw [eigen H hx,eigen H hy,map_smul C.B,LinearMap.smul_apply,map_smul,smul_eq_mul,
    smul_eq_mul,← mul_assoc,← Complex.ofReal_mul,← Real.exp_add] at h
  by_contra hn
  have he := mul_right_cancel₀ hn (h.trans (one_mul _).symm)
  rw [← Complex.ofReal_one,← Real.exp_zero] at he
  have hh := Real.exp_injective (Complex.ofReal_injective he)
  norm_num at hh

omit [FiniteDimensional ℂ V] in
theorem scaled {x : V} (h : x ∈ plus H) (t : Coord R.rank) : H.scale t x ∈ plus H := by
  apply of_eigen
  rw [← mul_apply_eq_comp,← H.scale_add,add_comm,H.scale_add,mul_apply_eq_comp,eigen H h,map_smul]

omit [FiniteDimensional ℂ V] in
theorem ordered_entry {i j : I} (hi : test H i ≤ 0) (hj : 0 < test H j)
    (s : ℝ) (hs : 0 ≤ s) :
    signs H (s • height R) i ≤ 0 ∧ 0 ≤ signs H (s • height R) j := by
  have hh (a : Fin R.rank) : 0 ≤ s * height R a :=
    mul_nonneg hs (le_trans (by positivity) (height_bound R a))
  unfold test at hi hj
  unfold signs at hi hj ⊢
  constructor
  · rcases he : H.spectrum.enum i with ⟨a,b,(_|_)⟩|k <;>
      norm_num [Weights.axis,Weights.pm,he] at hi
    · simpa [Weights.axis,Weights.pm] using hh a
    · simp [Weights.axis]
  · rcases he : H.spectrum.enum j with ⟨a,b,(_|_)⟩|k <;>
      norm_num [Weights.axis,Weights.pm,he] at hj
    simpa [Weights.axis,Weights.pm] using hh a

end BMSZ.Analysis.OpenCell.Compact.Wallach
