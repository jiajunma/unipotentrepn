import CombUnipotent.Analysis.CartanJacobianFrame
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Regular parameters and exceptional walls

All coordinate mirrors are removable, including the last coordinate in
split D where that mirror need not annihilate the Weyl product.
-/

noncomputable section

namespace BMSZ.Analysis.Polar

open Real MeasureTheory Set RootDensity
open scoped ENNReal

variable (R : Signature)

def walls : Set (Coord R.rank) :=
  (⋃ a : R.Positive, {t | R.rootVal t a = 0}) ∪
    (⋃ i : Fin R.rank, {t : Coord R.rank | t i = 0})

theorem walls_closed : IsClosed (walls R) := by
  apply IsClosed.union <;> apply isClosed_iUnion_of_finite <;> intro i
  · exact isClosed_eq (R.rootLin i).continuous_of_finiteDimensional continuous_const
  · exact isClosed_eq (continuous_apply i) continuous_const

theorem lin_ne (a : R.Positive) : R.rootLin a ≠ 0 := by
  rintro h
  have he := DFunLike.congr_fun h (fun j ↦ if j = a.1 then 1 else 0)
  rcases a with ⟨i, (⟨j, (_|_), k⟩ | k | k)⟩
  · have hn := (Finset.mem_Ioi.mp j.property).ne'
    simp [Signature.rootVal,hn] at he
  · have hn := (Finset.mem_Ioi.mp j.property).ne'
    simp [Signature.rootVal,hn] at he
  · simp [Signature.rootVal] at he
  · simp [Signature.rootVal] at he

theorem walls_null : volume (walls R) = 0 := by
  apply measure_union_null <;> apply measure_iUnion_null <;> intro i
  · exact Measure.addHaar_submodule volume (LinearMap.ker (R.rootLin i))
      (mt LinearMap.ker_eq_top.mp (lin_ne R i))
  · let p : Coord R.rank →ₗ[ℝ] ℝ := LinearMap.proj i
    refine Measure.addHaar_submodule volume (LinearMap.ker p) ?_
    intro h
    have he := DFunLike.congr_fun (LinearMap.ker_eq_top.mp h) (fun _ ↦ 1)
    simp [p] at he

theorem root_ne {t : Coord R.rank} (ht : t ∉ walls R) : R.rootProd sinh t ≠ 0 := by
  rw [← R.prod_rootVal]
  refine Finset.prod_ne_zero_iff.mpr fun a _ ↦ ?_
  intro h
  rw [sinh_eq,div_eq_zero_iff] at h
  have he := Real.exp_injective (sub_eq_zero.mp (h.resolve_right (by norm_num)))
  exact ht (.inl (mem_iUnion.mpr ⟨a,show R.rootVal t a = 0 by linarith⟩))

theorem root_cont : Continuous (R.rootProd sinh) := by
  unfold Signature.rootProd
  fun_prop

theorem off_walls (S : Set (Coord R.rank)) : S \ walls R =ᵐ[volume] S := by
  refine ae_eq_set.mpr ⟨by rw [sdiff_eq_empty.mpr sdiff_subset,measure_empty],?_⟩
  exact measure_mono_null (by grind) (walls_null R)

theorem exceptional_null {X : Type*} [MeasureSpace X] {N : Set X}
    (hn : volume N = 0) {Z : Set (X × Coord R.rank)}
    (hz : Z ⊆ N ×ˢ univ ∪ univ ×ˢ walls R) : volume Z = 0 := by
  apply measure_mono_null hz
  rw [Measure.volume_eq_prod]
  apply measure_union_null <;> rw [Measure.prod_prod] <;> simp [hn,walls_null]

end BMSZ.Analysis.Polar
