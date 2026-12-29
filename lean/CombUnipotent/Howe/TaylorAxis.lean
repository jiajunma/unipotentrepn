import CombUnipotent.Howe.AxisEstimate

/-!
# Taylor expansion along a lifted one-parameter group

We use a seminorm estimate with no factorial gain in the remainder.
This suffices uniformly for compactly supported kernels with prescribed
moments in the ordered coordinates.
-/

noncomputable section
namespace BMSZ.Howe.Scale.Taylor
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Finset

def weight (k : ℕ) (t : ℝ) : ℂ := (t : ℂ)^k / k.factorial

theorem weight_zero (t : ℝ) : weight 0 t = 1 := by simp [weight]

theorem weight_bound (k : ℕ) (t : ℝ) : ‖weight k t‖ ≤ ‖t‖ ^ k := by
  rw [weight,norm_div,norm_pow,Complex.norm_real,Complex.norm_natCast]
  exact div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)

theorem weight_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (weight (k+1)) (weight k t) t := by
  have h : HasDerivAt (fun y : ℝ ↦ (y:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  convert (h.pow (k+1)).div_const ((k+1).factorial:ℂ) using 1
  · rfl
  simp only [weight,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
    Nat.add_sub_cancel,mul_one]
  have h' : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  field_simp

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E]

def partialSum (D : E →L[ℂ] E) (m : ℕ) (t : ℝ) (x : E) : E :=
  ∑ k ∈ range m, weight k t • ((D ^ k) x)

theorem at_zero (D : E →L[ℂ] E) (m : ℕ) (x : E) : partialSum D (m+1) 0 x = x := by
  rw [partialSum,sum_range_succ']
  simp [weight]

theorem sum_deriv (D : E →L[ℂ] E) (m : ℕ) (x : E) (L : E →L[ℂ] ℂ) (t : ℝ) :
    HasDerivAt (fun y ↦ L (partialSum D (m+1) y x)) (L (partialSum D m t (D x))) t := by
  have e (y : ℝ) : L (partialSum D (m+1) y x) =
      (∑ k ∈ range m, weight (k+1) y * L ((D^k) (D x))) + L x := by
    rw [partialSum,sum_range_succ',weight_zero,one_smul,pow_zero,one_apply_eq_self,map_add,map_sum]
    simp only [map_smul,smul_eq_mul,pow_succ,mul_apply_eq_comp]
  simp_rw [e]
  rw [partialSum,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact (HasDerivAt.fun_sum (u := range m) fun k _ ↦
    (weight_deriv k t).mul_const (L ((D^k) (D x)))).add_const _

end BMSZ.Howe.Scale.Taylor

namespace BMSZ.Howe.Scale.Taylor
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Frechet

variable {G E : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] {π : G →* (E →L[ℂ] E)} {d : ℝ → G}
  {D : E →L[ℂ] E}

theorem axis_remainder (q : Controlled π) (hd : Direction d) (h : Generates π d D)
    {C : ℝ} (hC : 0 < C) (hc : ∀ t : ℝ, ‖t‖ ≤ 1 → q.cost (d t) ≤ C)
    (m : ℕ) (x : E) {t : ℝ} (ht : ‖t‖ ≤ 1) :
    q.p (π (d t) x - partialSum D m t x) ≤ C * q.p ((D ^ m) x) * ‖t‖ ^ m := by
  induction m generalizing t x with
  | zero =>
    simpa [partialSum] using (q.bound (d t) x).trans
      (mul_le_mul_of_nonneg_right (hc _ ht) (apply_nonneg _ _))
  | succ m ih =>
    obtain ⟨L,hL,he⟩ := norming q.cont (π (d t) x - partialSum D (m+1) t x)
    let a (s : ℝ) := L (π (d s) (D x)) - L (partialSum D m s (D x))
    have hb (s : ℝ) (hs : s ∈ Metric.closedBall (0:ℝ) ‖t‖) :
        ‖a s‖ ≤ C * q.p ((D^m) (D x)) * ‖t‖^m := by
      rw [Metric.mem_closedBall,dist_zero_right] at hs
      unfold a
      rw [← map_sub]
      exact (hL _).trans ((ih (D x) (hs.trans ht)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs m)
          (mul_nonneg hC.le (apply_nonneg _ _))))
    have hm := (convex_closedBall (0:ℝ) ‖t‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ ((h x L s).sub (sum_deriv D m x L s)).hasDerivWithinAt) hb
      (Metric.mem_closedBall_self (norm_nonneg t)) (show t ∈ Metric.closedBall (0:ℝ) ‖t‖ by simp)
    rw [← he,map_sub,pow_succ D,mul_apply_eq_comp,pow_succ,← mul_assoc]
    simpa only [Pi.sub_apply,hd.zero,map_one,one_apply_eq_self,at_zero,sub_self,sub_zero] using hm

end BMSZ.Howe.Scale.Taylor
