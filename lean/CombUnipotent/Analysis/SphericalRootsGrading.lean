import CombUnipotent.Analysis.SphericalRootsGeneration

/-! # Strictly differentiable graded laws are triangular in increasing weights -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open RootDensity Topology Filter Real

variable {R : Signature} {n : ℕ} (o : Order R n)

def gradedOrder : Order R n :=
  (Tuple.sort (w o (height R))).trans o

theorem gradedOrder_mono : Monotone (w (gradedOrder o) (height R)) :=
  Tuple.monotone_sort (w o (height R))

namespace Grading

def δ (s : ℝ) := dilate (w o (s • height R))

theorem value (s : ℝ) (x : Coord n) (i : Fin n) :
    δ o s x i = exp (-(s * w o (height R) i)) * x i := by
  rw [δ,dilate,w_smul]

theorem small (h : Monotone (w o (height R))) (i : Fin n) (x y : Coord n)
    (he : ∀ j, j < i → x j = y j) (s : ℝ) (hs : 0 ≤ s) :
    ‖δ o s x - δ o s y‖ ≤ exp (-(s * w o (height R) i)) * ‖x-y‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Pi.sub_apply,value,value,← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  rcases lt_or_ge j i with hj|hj
  · rw [he j hj,sub_self,norm_zero,mul_zero]
    positivity
  · exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (h hj) hs)))
      (norm_le_pi_norm (x-y) j) (norm_nonneg _) (exp_pos _).le

variable {F : Coord n × Coord n → Coord n} {D : Coord n × Coord n →L[ℝ] Coord n}

theorem norm_at_zero (hd : HasStrictFDerivAt F D 0) (he : ∀ x, F (x,0) = x)
    (x : Coord n) : D (x,0) = x := by
  let f := ContinuousLinearMap.inl ℝ (Coord n) (Coord n)
  have hh : HasStrictFDerivAt F D (f 0) := by rw [map_zero]; exact hd
  have hh' : HasFDerivAt id (D.comp f) 0 := by
    rw [show id = fun z ↦ F (f z) from funext fun z ↦ (he z).symm]
    exact (hh.comp 0 f.hasStrictFDerivAt).hasFDerivAt
  have hi := hh'.unique (hasStrictFDerivAt_id (𝕜 := ℝ) _).hasFDerivAt
  exact DFunLike.congr_fun hi x

theorem estimate (h : Monotone (w o (height R))) (hd : HasStrictFDerivAt F D 0)
    (he : ∀ x, F (x,0) = x)
    (hδ : ∀ s x y, F (δ o s x,δ o s y) = δ o s (F (x,y)))
    (y : Coord n) (i : Fin n) (x z : Coord n) (hx : ∀ j, j < i → x j = z j)
    (ε : ℝ) (hε : 0 < ε) :
    ‖F (x,y) i - F (z,y) i - (x i - z i)‖ ≤ ε * ‖x-z‖ := by
  have ht := ((shrink o x).prodMk_nhds (shrink o y)).prodMk_nhds
    ((shrink o z).prodMk_nhds (shrink o y))
  obtain ⟨s,hs,ha⟩ := ((eventually_ge_atTop 0).and
    (ht.eventually (hd.isLittleO.def hε))).exists
  change ‖F (δ o s x,δ o s y) - F (δ o s z,δ o s y) -
    D ((δ o s x,δ o s y) - (δ o s z,δ o s y))‖ ≤
      ε * ‖(δ o s x,δ o s y) - (δ o s z,δ o s y)‖ at ha
  rw [Prod.mk_sub_mk,sub_self,norm_at_zero hd he,Prod.norm_mk,norm_zero,
    max_eq_left (norm_nonneg _),hδ,hδ] at ha
  have hb := (norm_le_pi_norm _ i).trans (ha.trans
    (mul_le_mul_of_nonneg_left (small o h i x z hx s hs) hε.le))
  simp only [Pi.sub_apply,value,← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at hb
  rw [mul_left_comm] at hb
  rw [Real.norm_eq_abs]
  exact le_of_mul_le_mul_left hb (exp_pos _)

theorem triangular (h : Monotone (w o (height R))) (hd : HasStrictFDerivAt F D 0)
    (he : ∀ x, F (x,0) = x)
    (hδ : ∀ s x y, F (δ o s x,δ o s y) = δ o s (F (x,y))) (y : Coord n) :
    Triangular.Translates (fun x ↦ F (x,y)) := by
  intro i x z hx
  have ht : Tendsto (fun ε : ℝ ↦ ε * ‖x-z‖) (𝓝[>] 0) (𝓝 0) := by
    have hv : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using hv.mul_const ‖x-z‖
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hu := ge_of_tendsto ht (hp.mono
    (fun ε hε ↦ estimate o h hd he hδ y i x z hx ε hε))
  have hi := norm_le_zero_iff.mp hu
  dsimp only
  linarith

end Grading
end BMSZ.Analysis.Positive.ClassicalRoots
