import CombUnipotent.Annihilator.OrbitDifference
import CombUnipotent.Annihilator.CorootSpan

/-! # The linear centre in the moment argument -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

open LieAlgebra LieModule

theorem central_letter (H : B.h) (hz : H.val ∈ center ℂ D.L) :
    D.gen H.val ∈ Subalgebra.center ℂ D.U := by
  apply Arrays.central_of_generators
  intro x
  apply sub_eq_zero.mp
  rw [← D.bracket_gen,ad_apply,(mem_maxTrivSubmodule ℂ D.L D.L H.val).mp hz x,map_zero]

theorem central_value (H : B.h) (hz : H.val ∈ center ℂ D.L) (μ : B.Weight) :
    R.canonical.χ μ ⟨_,central_letter H hz⟩ = (μ-R.rho) H := by
  let b := Basis.ofVectorSpace ℂ B.b
  rw [← R.top_central b]
  have hm := R.top_borel b μ 1 (B.intoBorel H)
  rw [one_mul,R.coefficient_one,one_mul,show B.pr (B.intoBorel H) = H from B.fixes H] at hm
  exact hm

theorem central_equal (H : B.h) (hz : H.val ∈ center ℂ D.L)
    {μ ν : B.Weight} (hc : R.canonical.χ μ = R.canonical.χ ν) : μ H = ν H := by
  have h := R.central_value H hz μ
  rw [hc,R.central_value H hz,LinearMap.sub_apply,LinearMap.sub_apply] at h
  exact (sub_left_inj.mp h).symm

variable [Fintype R.weyl] (μ ν : B.Weight)

theorem central_factor (hc : R.canonical.χ μ = R.canonical.χ ν)
    (H : B.h) (hz : H.val ∈ center ℂ D.L) (f : B.Weight → ℂ) :
    R.orbitDiff μ ν (B.weightEval H * f) = μ H * R.orbitDiff μ ν f := by
  have ha (w : R.weyl) : B.weightEval H (w.val μ) = μ H :=
    R.central_equal H hz (R.character_invariant R.canonical μ w).symm
  have hb (w : R.weyl) : B.weightEval H (w.val ν) = μ H :=
    R.central_equal H hz ((R.character_invariant R.canonical ν w).symm.trans hc.symm)
  rw [orbitDiff_apply,orbitDiff_apply,mul_sub,Finset.mul_sum,Finset.mul_sum]
  simp only [Pi.mul_apply,ha,hb]

end Flag.Roots
end BMSZ.Counting.Continuation.AV
