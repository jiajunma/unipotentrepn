import CombUnipotent.Annihilator.SimpleRootLimit
import CombUnipotent.Annihilator.WeightDifference
import CombUnipotent.Annihilator.IntegralSupport
import CombUnipotent.Annihilator.ReverseString
import CombUnipotent.Annihilator.RootStringFull

/-! # Opposite weights of the simple root strings
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

open StringOperator

/-- Every nonzero weight space has a nonzero reflected weight space.
The argument interchanges the raising and lowering operators when
the integral coroot value is negative. -/
theorem reflected_weight {δ μ : B.Weight} {M : Fibre D.U}
    (hq : R.IsSimpleQuotient (δ + R.rho) M)
    (hi : δ ∈ R.weightGroup) (hd : R.DominantWeight δ)
    (a : R.simples) {x : M.V} (hx : x ∈ B.spaceAt M μ) (hn : x ≠ 0) :
    ∃ y ∈ B.spaceAt M (R.reflect a.val μ), y ≠ 0 := by
  obtain ⟨e, f, he, hf, hef⟩ := R.root_pair _ a.val.prop
  obtain ⟨i, hi'⟩ := R.sub_integral_lattice hi (R.difference_lattice hq hx hn) _ a.val.prop
  let H := M.d (D.gen (R.coroot a.val.val).val)
  let E := M.d (D.gen e)
  let F := M.d (D.gen f)
  have ht : H x = μ (R.coroot a.val.val) • x := hx _
  have hc := pair_action M hef
  have hs := coroot_steps M R a.val he hf
  have hl := R.integrable_pair hq hi hd a he hf hef x
  rw [R.reflect_apply]
  cases i with
  | ofNat m =>
    have hm : μ (R.coroot a.val.val) = (m : ℂ) := by simpa using hi'
    rw [hm] at ht ⊢
    obtain ⟨k, hk⟩ := opposite_power H E F m hc hs.1 hs.2 x hn ht hl.1
    refine ⟨_, ?_, hk⟩
    intro T
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    exact weight_after_string (M.d (D.gen T.val)) E F (μ T) (a.val.val T)
      (root_action M he T) (root_action M hf T) x (hx T) k m
  | negSucc m =>
    have hm : μ (R.coroot a.val.val) = -((↑(m+1 : ℕ)) : ℂ) := by simpa using hi'
    have hr := reverse_string H E F hc hs.1 hs.2
    have ht' : (-H) x = ((↑(m+1 : ℕ)) : ℂ) • x := by
      rw [LinearMap.neg_apply, ht, hm, neg_smul, neg_neg]
    obtain ⟨k, hk⟩ := opposite_power (-H) F E (m+1) hr.1 hr.2.1 hr.2.2 x hn ht' hl.2
    refine ⟨_, ?_, hk⟩
    intro T
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hm, neg_mul]
    have w := weight_after_string (M.d (D.gen T.val)) F E (μ T) (-(a.val.val T))
      (root_action M hf T) (by rw [neg_neg]; exact root_action M he T) x (hx T) k (m+1)
    rwa [mul_neg] at w

end BMSZ.Counting.Continuation.AV.Flag.Roots
