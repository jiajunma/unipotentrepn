import CombUnipotent.Annihilator.DescentRay
import CombUnipotent.Annihilator.DescentUnit
import CombUnipotent.Annihilator.WallMinimum

/-! # A point on just the given wall in the full integral weight coset
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Work in the full integral lattice to avoid an unwarranted
existence claim for the original intermediate lattice. -/
theorem single_integral_wall (lam : B.Weight) (a : R.positive) (ha : R.simpleIntegral lam a) :
    ∃ q : R.fullWeights.Q, R.DominantWeight (lam+q.val) ∧
      ∀ b : R.positive, (lam+q.val) (R.coroot b.val) = 0 ↔ b = a := by
  obtain ⟨d,hd,h0⟩ := R.shift_to_wall lam a ha.1
  obtain ⟨y,hy,hy0,hy'⟩ := R.wall_ray lam a ha
  choose k hk using fun b : R.positive ↦ exists_nat_gt (-((lam+d) (R.coroot b.val)).re)
  let n := ∑ b : R.positive, k b
  let q : R.fullWeights.Q := ⟨d+n • y,R.fullWeights.Q.add_mem hd (R.fullWeights.Q.nsmul_mem hy n)⟩
  have hq : lam + q.val = (lam+d)+n • y := (add_assoc _ _ _).symm
  have he : (lam+q.val) (R.coroot a.val) = 0 := by
    rw [hq,LinearMap.add_apply,LinearMap.smul_apply,h0,hy0,smul_zero,add_zero]
  have hp (b : R.positive) (hi : R.integral (lam+q.val) b.val) (hne : b ≠ a) :
      0 < ((lam+q.val) (R.coroot b.val)).re := by
    have hkn : k b ≤ n := Finset.single_le_sum (f := k)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
    have hb : (k b : ℝ) ≤ n := by exact_mod_cast hkn
    have hyb := hy' b ((integral_shift R.fullWeights lam q b.prop).mp hi) hne
    have hm := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) n) hyb
    rw [hq,LinearMap.add_apply,LinearMap.smul_apply,nsmul_eq_mul,Complex.add_re,
      Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
    linarith [hk b]
  refine ⟨q,?_,?_⟩
  · intro b hb m h
    have hi : R.integral (lam+q.val) b := ⟨-((m : ℤ)+1),by simpa using h⟩
    have hn : (lam+q.val) (R.coroot b) ≠ 0 := by
      intro hz
      have e := h.symm.trans hz
      have e' := congrArg Complex.re e
      rw [Complex.neg_re,Complex.add_re,Complex.natCast_re,Complex.one_re,Complex.zero_re] at e'
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hn' : (⟨b,hb⟩ : R.positive) ≠ a := fun e ↦ hn (by
      change (lam+q.val) (R.coroot (⟨b,hb⟩ : R.positive).val) = 0
      rw [e,he])
    have hl : 0 < ((lam+q.val) (R.coroot b)).re := hp ⟨_,hb⟩ hi hn'
    rw [h,Complex.neg_re,Complex.add_re,Complex.natCast_re,Complex.one_re] at hl
    linarith [Nat.cast_nonneg (α := ℝ) m]
  intro b
  refine ⟨fun hz ↦ ?_,fun e ↦ e.symm ▸ he⟩
  by_contra hn
  have ht := hp b ⟨0,by rw [hz,Int.cast_zero]⟩ hn
  simp [hz] at ht

end BMSZ.Counting.Continuation.AV.Flag.Roots
