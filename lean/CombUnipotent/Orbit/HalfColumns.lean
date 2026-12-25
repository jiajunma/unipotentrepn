import CombUnipotent.Orbit.HalfRank
import CombUnipotent.Orbit.Mixed

/-! # The very even specialization of the Barbasch–Vogan calculation -/

noncomputable section

namespace BMSZ.Orbit.HalfFlag
open Module LinearMap ClassicalSpace DualPart

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs ys : DualPart}

theorem repeated (hs : xs.SortedGE) (i : ℕ) {j : ℕ} (hj : j ≤ 1) :
    (glRaw [] xs).getD (2*i+j) 0 = xs.getD i 0 := by
  have h (r : ℕ) : r < (glRaw [] xs).getD (2*i+j) 0 ↔ r < xs.getD i 0 := by
    rw [← width_iff (glRaw_sorted _ _),← width_iff hs,glRaw_width,
      show width [] r = 0 by simp [width]]
    omega
  have ha := h ((glRaw [] xs).getD (2*i+j) 0)
  have hb := h (xs.getD i 0)
  omega

/-- In (2.11) with empty good diagram, the full list of Jordan
columns consists of two adjacent copies of each GL column. -/
theorem very_even_columns (h : DualOrbit xs .D) (hg : goodRows xs .D = [])
    (ht : HasColumns T (bvFull xs .D)) :
    HasColumns T (glRaw [] (glColumns xs .D)) := by
  apply of_height ht.nilpotent
  intro i
  rw [← ht.height,h.bv_columns,hg]
  rfl

theorem block_columns (ht : HasColumns T (glRaw [] xs)) (hs : xs.SortedGE) :
    HasColumns (block T) xs := by
  apply of_height (nilpotent ht.nilpotent)
  intro i
  rw [column_block,← ht.height,repeated hs i le_rfl]

theorem dim_space (ht : HasColumns T (glRaw [] xs)) (hs : xs.SortedGE) :
    finrank ℂ (space T) = xs.sum := (block_columns ht hs).size.symm

theorem dim_half (ht : HasColumns T (glRaw [] xs)) (hs : xs.SortedGE) :
    2 * finrank ℂ (space T) = finrank ℂ V := by
  rw [dim_space ht hs,← ht.size,glRaw_sum,List.sum_nil,zero_add]

theorem even_rank (ht : HasColumns T (glRaw [] xs)) (hs : xs.SortedGE) (i : ℕ) :
    powerRank T (2*i) = 2 * (xs.drop i).sum := by
  induction i with
  | zero => rw [mul_zero,rank_zero,List.drop_zero,← ht.size,glRaw_sum,List.sum_nil,zero_add]
  | succ i ih =>
    have h := rank_step T (2*i)
    rw [ih,rank_step T (2*i+1),← ht.height,← ht.height,repeated hs i le_rfl,
      show (glRaw [] xs).getD (2*i) 0 = xs.getD i 0 from repeated hs i (j := 0) (by decide),
      drop_step xs i] at h
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    omega

/-- No orthogonal element of negative determinant can centralize
a skew map with doubled columns. -/
theorem det_centralizer (h : T ∈ C.g) (ht : HasColumns T (glRaw [] xs)) (hs : xs.SortedGE)
    {f : V ≃ₗ[ℂ] V} (hf : f ∈ C.isometryGroup) (hc : ∀ x, T (f x) = f (T x)) :
    LinearMap.det f.toLinearMap = 1 :=
  (null h).det_stabilizer (dim_half ht hs) hf (functorial (f := f.toLinearMap) hc)

end BMSZ.Orbit.HalfFlag
