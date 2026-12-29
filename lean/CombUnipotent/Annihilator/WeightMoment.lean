import CombUnipotent.Annihilator.ClassProfile
import Mathlib.Algebra.BigOperators.Finprod

/-! # Homogeneous terms of finite sums of formal exponentials -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData}

namespace Flag
variable (B : Flag D)

/-- The d-th term multiplied by d factorial. Only used for finite
numerators. The unnormalized convention agrees with (3.10). -/
def moment (f : B.Weight → ℂ) (d : ℕ) : B.h → ℂ :=
  ∑ᶠ μ : B.Weight, f μ • (⇑μ : B.h → ℂ)^d

def evaluatePowers (d : ℕ) : KGroup B.Weight →ₗ[ℂ] (B.h → ℂ) :=
  Finsupp.linearCombination ℂ fun μ : B.Weight ↦ (⇑μ : B.h → ℂ)^d

theorem moment_fin (p : KGroup B.Weight) (d : ℕ) :
    B.moment p d = B.evaluatePowers d p := by
  unfold moment evaluatePowers
  rw [Finsupp.linearCombination_apply,Finsupp.sum]
  apply finsum_eq_sum_of_support_subset
  intro μ hm
  apply Finsupp.mem_support_iff.mpr
  intro he
  exact hm (by change p μ • (⇑μ : B.h → ℂ)^d = 0; rw [he,zero_smul])

theorem evaluate_delta (d : ℕ) (ν : B.Weight) :
    B.evaluatePowers d (irrBasis B.Weight ν) = (⇑ν : B.h → ℂ)^d := by
  rw [irrBasis,Finsupp.coe_basisSingleOne,evaluatePowers,Finsupp.linearCombination_single,one_smul]

theorem delta (ν μ : B.Weight) : irrBasis B.Weight ν μ = if μ = ν then 1 else 0 := by
  rw [irrBasis,Finsupp.coe_basisSingleOne,Finsupp.single_apply]

end Flag
end BMSZ.Counting.Continuation.AV
