import CombUnipotent.CountingProof.WeylCorrection

/-! # Signs of nonzero Cartan coordinates and the numerical label (8.4) -/

noncomputable section

namespace BMSZ.Counting.Paired
open Equiv SignedPerm
open scoped Classical
variable {I : Type}

open Finset

/-- A weight is recorded at twice its value to keep the coordinates integral. -/
def Fixes (x : I → ℤ) (g : SignedPerm I) : Prop :=
  ∀ i, (x (g.π i) : ℂ) = g.ε i * x i

def signOf (x : I → ℤ) : SignedPerm I :=
  ⟨1,fun i ↦ if x i < 0 then -1 else 1,fun i ↦ by split <;> simp⟩

theorem sign_weight (x : I → ℤ) (i : I) : (x i : ℂ) = (signOf x).ε i * (x i).natAbs := by
  by_cases h : x i < 0
  · have he : ((x i).natAbs : ℤ) = -x i := Int.ofNat_natAbs_of_nonpos h.le
    have hn : ((x i).natAbs : ℂ) = -x i := by rw [← Int.cast_natCast,he,Int.cast_neg]
    simp [signOf,h,hn]
  · have he : ((x i).natAbs : ℤ) = x i := Int.natAbs_of_nonneg (le_of_not_gt h)
    have hn : ((x i).natAbs : ℂ) = x i := by rw [← Int.cast_natCast,he]
    simp [signOf,h,hn]

theorem fixes_iff {x : I → ℤ} (hx : ∀ i, x i ≠ 0) (g : SignedPerm I) :
    Fixes x g ↔ (∀ i, (x (g.π i)).natAbs = (x i).natAbs) ∧
      g = signOf x * permute g.π * (signOf x)⁻¹ := by
  have hp (i : I) (ha : (x (g.π i)).natAbs = (x i).natAbs) :
      (x (g.π i) : ℂ) = (signOf x).ε (g.π i) * (signOf x).ε i * x i := by
    rw [sign_weight x (g.π i),ha,sign_weight x i,← mul_assoc, mul_assoc _ _ ((signOf x).ε i),
      (signOf x).sq, mul_one]
  have hε (i) : (signOf x * permute g.π * (signOf x)⁻¹).ε i =
      (signOf x).ε (g.π i) * (signOf x).ε i := by
    rw [mul_sign,mul_sign,permute_sign,mul_one]
    rfl
  constructor
  · intro h
    have he (i) : (x (g.π i)).natAbs = (x i).natAbs := by
      have hv := h i
      rcases g.signs i with h|h
      · rw [h,one_mul] at hv
        exact congrArg Int.natAbs (by exact_mod_cast hv)
      · rw [h,neg_one_mul] at hv
        exact (congrArg Int.natAbs (show x (g.π i) = -x i by exact_mod_cast hv)).trans
          (Int.natAbs_neg _)
    refine ⟨he,SignedPerm.ext (by simp [signOf]) (funext fun i ↦ ?_)⟩
    have hz : (x i : ℂ) ≠ 0 := by exact_mod_cast hx i
    have hs := mul_right_cancel₀ hz ((h i).symm.trans (hp i (he i)))
    exact hs.trans (hε i).symm
  · rintro ⟨ha,hg⟩ i
    rw [hp i (ha i)]
    exact congrArg (· * (x i : ℂ)) ((hε i).symm.trans
      (congrArg (fun k : SignedPerm I ↦ k.ε i) hg).symm)

variable [Fintype I]

def negatives (x : I → ℤ) := #(univ.filter fun i ↦ x i < 0)

theorem sign_parity (x : I → ℤ) : parity (signOf x) = (-1 : ℂ) ^ negatives x := by
  simp only [parity_apply,signOf,negatives,← prod_filter,prod_const]

theorem branch_sign (n m : ℕ) :
    (branch n m).eigen = (-1 : ℂ) ^ (n/2) * (-1) ^ m := by
  rw [← pow_add,neg_one_pow_eq_ite]
  simp only [Nat.even_iff]
  unfold branch
  split_ifs <;> simp only [Branch.eigen] <;> omega

end BMSZ.Counting.Paired
