import CombUnipotent.Theory.GenuineCartanLines

/-! # A real symplectic matrix centralizing the split torus is diagonal -/

noncomputable section

namespace BMSZ.Theory.GenuineCartan
open Counting Counting.BlockSigns
open SplitVogan (Torus Character pull)
open scoped Classical

open ClassicalSpace (Coord symplectic)
open scoped ComplexConjugate
variable {n : ℕ}

theorem cross (i : Fin n) : (symplectic n).B (first i) (second i) = 1 := by
  change (first i).1 ⬝ᵥ (second i).2 - (first i).2 ⬝ᵥ (second i).1 = _
  simp [first,second]

theorem real_entry (v : (symplectic n).realGroup) (i : Fin n) :
    (((v.val (first i)).1 i).re : ℂ) = (v.val (first i)).1 i := by
  have hs : (symplectic n).J (first i) = first i := by
    change star (first i) = _
    ext j <;> by_cases he : j = i <;> simp [first,he]
  have hc := v.property.2 (first i)
  rw [hs] at hc
  change star (v.val (first i)) = v.val (first i) at hc
  have he := congrArg (fun x ↦ (x.1 i).im) hc
  simp only [Prod.fst_star,Pi.star_apply,Complex.star_def,Complex.conj_im] at he
  refine Complex.ext ?_ ?_
  · rfl
  rw [Complex.ofReal_im]
  linarith

theorem centralizer {v : (symplectic n).realGroup} (h : ∀ a, v * axis n a = axis n a * v) :
    ∃ a, v = axis n a := by
  have hw (i : Fin n) (x : Plane n) :
      scale (test i) (v.val x) = v.val (scale (test i) x) :=
    congrArg (fun u ↦ u.val x) (h (test i)).symm
  let r (i : Fin n) := (v.val (first i)).1 i
  let s (i : Fin n) := (v.val (second i)).2 i
  have hr (i) : v.val (first i) = r i • first i :=
    eigen_first (by rw [hw,scale_first,map_smul])
  have hs (i) : v.val (second i) = s i • second i :=
    eigen_second (by rw [hw,scale_second,map_smul])
  have he (i) : r i * s i = 1 := by
    have := v.property.1 (first i) (second i)
    rw [hr,hs,map_smul,map_smul,LinearMap.smul_apply,cross] at this
    simpa [mul_comm] using this
  have hn (i) : (r i).re ≠ 0 := by
    intro hz
    have hz' : r i = 0 := (real_entry v i).symm.trans (by rw [show (v.val (first i)).1 i = r i
      from rfl,hz,Complex.ofReal_zero])
    have hne := he i
    rw [hz',zero_mul] at hne
    exact zero_ne_one hne
  let a : Torus n := fun i ↦ Units.mk0 (r i).re (hn i)
  refine ⟨a,Subtype.ext (determined ?_ ?_)⟩
  · intro i
    rw [hr,first_axis]
    exact congrArg (fun z : ℂ ↦ z • first i) (real_entry v i).symm
  intro i
  rw [hs,second_axis,show ((a i).val : ℂ) = r i from real_entry v i,
    inv_eq_of_mul_eq_one_right (he i)]

end BMSZ.Theory.GenuineCartan
