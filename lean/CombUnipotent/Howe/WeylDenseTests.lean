import CombUnipotent.Annihilator.FullWeights
import CombUnipotent.Annihilator.ReflectPair
import CombUnipotent.Annihilator.WeylDifference
import CombUnipotent.Annihilator.RegularShift
import CombUnipotent.Annihilator.Powers

/-! # Polynomial density of the shifted finite tests on the full Cartan dual -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Polynomial
open scoped Classical
set_option maxHeartbeats 900000

variable {D : LieData} {B : Flag D}

namespace Flag.Roots
variable (R : B.Roots)

/-- Polynomiality along every affine parameter line, including constant lines. -/
def onWeightLines (f : B.Weight → ℂ) : Prop :=
  ∀ x y : B.Weight, ∃ p : ℂ[X], ∀ t : ℂ, p.eval t = f (x + t • y)

theorem line_zero_nat {p : ℂ[X]} (h : ∀ n : ℕ, p.eval (n : ℂ) = 0) : p = 0 := by
  apply p.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
  rintro _ ⟨n,rfl⟩
  exact (h n).trans (eval_zero.symm)

theorem subgroup_interpolation (A : AddSubgroup B.Weight) (x : B.Weight)
    (hx : x ∈ Submodule.span ℂ (A : Set B.Weight)) (f : B.Weight → ℂ)
    (hf : onWeightLines f) (hz : ∀ μ ∈ A, f μ = 0) : f x = 0 := by
  induction hx using Submodule.span_induction generalizing f with
  | mem y hy => exact hz y hy
  | zero => exact hz _ A.zero_mem
  | add y z _ _ ih ik =>
    apply ih (fun v ↦ f (v+z))
    · intro u v
      obtain ⟨p,hp⟩ := hf (u+z) v
      exact ⟨p,fun t ↦ by rw [hp,add_right_comm]⟩
    intro a ha
    apply ik (fun v ↦ f (a+v))
    · intro u v
      obtain ⟨p,hp⟩ := hf (a+u) v
      exact ⟨p,fun t ↦ by rw [hp,add_assoc]⟩
    exact fun b hb ↦ hz _ (A.add_mem ha hb)
  | smul c y _ ih =>
    obtain ⟨p,hp⟩ := hf 0 y
    simp only [zero_add] at hp
    have he : p = 0 := by
      apply line_zero_nat
      intro n
      rw [hp]
      apply ih (fun v ↦ f ((n : ℂ) • v))
      · intro u v
        obtain ⟨q,hq⟩ := hf ((n : ℂ) • u) ((n : ℂ) • v)
        exact ⟨q,fun t ↦ by simp only [hq,smul_add,smul_comm t (n : ℂ)]⟩
      intro b hb
      rw [Nat.cast_smul_eq_nsmul]
      exact hz _ (A.nsmul_mem hb n)
    rw [← hp,he,eval_zero]

/-- The orbit sum is integral even when the center has arbitrary complex coordinates. -/
theorem sum_integral [Fintype R.weyl] (x : B.Weight) :
    (∑ w : R.weyl, w.val x) ∈ R.allIntegral := by
  intro α hα
  let a : R.positive := ⟨α,hα⟩
  let f : R.weyl → ℂ := fun w ↦ w.val x (R.coroot α)
  have he (w : R.weyl) : f (Equiv.mulLeft (R.reflection a) w) = -f w :=
    R.reflect_negative_pair a (w.val x)
  have h := Equiv.sum_comp (Equiv.mulLeft (R.reflection a)) f
  simp only [he,Finset.sum_neg_distrib] at h
  have hh : (2 : ℂ) * ∑ w : R.weyl, f w = 0 := by
    rw [two_mul]
    exact neg_eq_iff_add_eq_zero.mp h
  refine ⟨0,?_⟩
  rw [LinearMap.sum_apply,Int.cast_zero]
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

/-- Every weight differs from an integral direction by a complex sum of roots. -/
theorem integral_span_all [Fintype R.weyl] (x : B.Weight) :
    x ∈ Submodule.span ℂ (R.allIntegral : Set B.Weight) := by
  let V := Submodule.span ℂ (R.allIntegral : Set B.Weight)
  have le : Submodule.span ℂ (R.positive : Set B.Weight) ≤ V := by
    apply Submodule.span_le.mpr
    intro a ha
    exact Submodule.subset_span (R.lattice_integer (AddSubgroup.subset_closure ha))
  have diff : ∑ w : R.weyl, (w.val x - x) ∈ V :=
    V.sum_mem (fun w _ ↦ le (R.weyl_difference w x))
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ] at diff
  have hm := V.sub_mem (Submodule.subset_span (R.sum_integral x)) diff
  rw [sub_sub_cancel] at hm
  have hn : (Fintype.card R.weyl : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa only [inv_smul_smul₀ hn] using V.smul_mem ((Fintype.card R.weyl : ℂ)⁻¹) hm

theorem eventually_dominant (μ : B.Weight) :
    ∃ k : ℕ, ∀ n ≥ k, R.DominantWeight (μ + n • ∑ b ∈ R.positive, b) := by
  choose k hk using fun a : R.positive ↦ exists_nat_gt (-(μ (R.coroot a.val)).re)
  refine ⟨∑ a : R.positive, k a,?_⟩
  intro n hn a ha m h
  have hb : (k ⟨a,ha⟩ : ℝ) ≤ n := by
    exact_mod_cast (Finset.single_le_sum (f := k) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨a,ha⟩ : R.positive))).trans hn
  have hm := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) (R.positive_sum_pair ⟨a,ha⟩)
  have hp : 0 < ((μ + n • ∑ b ∈ R.positive, b) (R.coroot a)).re := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,nsmul_eq_mul,Complex.add_re,
      Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    linarith [hk ⟨a,ha⟩]
  rw [h,Complex.neg_re,Complex.add_re,Complex.natCast_re,Complex.one_re] at hp
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem dominant_interpolation [Fintype R.weyl] (f : B.Weight → ℂ)
    (hf : onWeightLines f)
    (hz : ∀ δ ∈ R.weightGroup, R.DominantWeight δ → f (δ + R.rho) = 0) (η : B.Weight) :
    f η = 0 := by
  rw [← sub_add_cancel η R.rho]
  apply subgroup_interpolation R.allIntegral _ (R.integral_span_all _) (fun x ↦ f (x+R.rho))
  · intro u v
    obtain ⟨p,hp⟩ := hf (u + R.rho) v
    exact ⟨p, fun t ↦ by rw [hp,add_right_comm]⟩
  intro δ hi
  let s := ∑ b ∈ R.positive, b
  obtain ⟨k,hk⟩ := R.eventually_dominant δ
  obtain ⟨p,hp⟩ := hf (δ + R.rho) s
  have he : p = 0 := by
    apply p.eq_of_infinite_eval_eq
    have inj : Function.Injective (fun n : ℕ ↦ ((k+n : ℕ) : ℂ)) := by
      intro m n h
      exact Nat.add_left_cancel (Nat.cast_injective (R := ℂ) h)
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    change p.eval ((k+n : ℕ) : ℂ) = eval _ 0
    rw [hp,eval_zero,Nat.cast_smul_eq_nsmul,add_right_comm]
    exact hz _ (R.allIntegral.add_mem hi (R.allIntegral.nsmul_mem
      (R.lattice_integer R.positive_sum_mem) _)) (hk _ (Nat.le_add_right k n))
  simpa only [he,eval_zero,zero_smul,add_zero] using (hp 0).symm

end Flag.Roots

end BMSZ.Counting.Continuation.AV
