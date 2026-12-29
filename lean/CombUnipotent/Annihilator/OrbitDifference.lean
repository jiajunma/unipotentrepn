import CombUnipotent.Annihilator.TraceSymbol
import CombUnipotent.Annihilator.CharacterInvariant

/-! # Differences of orbit sums as tests for central characters -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)

open LieAlgebra LieModule
variable (K : D.InvariantForm)
variable [Fintype R.weyl] (μ ν : B.Weight)

/-- Both sums include stabilizer multiplicities. -/
def orbitDiff : Dual ℂ (B.Weight → ℂ) where
  toFun f := ∑ w : R.weyl, f (w.val μ) - ∑ w : R.weyl, f (w.val ν)
  map_add' f g := by
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_sub,Finset.smul_sum,RingHom.id_apply]

theorem orbitDiff_apply (f : B.Weight → ℂ) :
    R.orbitDiff μ ν f = ∑ w : R.weyl, f (w.val μ) - ∑ w : R.weyl, f (w.val ν) := rfl

theorem orbitDiff_central (hc : R.canonical.χ μ = R.canonical.χ ν)
    {ι : Type} (b : Basis ι ℂ B.b) (z : Subalgebra.center ℂ D.U) :
    R.orbitDiff μ ν (R.topMap b z.val) = 0 := by
  rw [orbitDiff_apply,sub_eq_zero]
  apply Finset.sum_congr rfl
  intro w _
  change R.highestCoefficient b (w.val μ) z.val = R.highestCoefficient b (w.val ν) z.val
  rw [R.top_central b _ R.canonical,R.top_central b _ R.canonical,
    ← R.character_invariant R.canonical μ,← R.character_invariant R.canonical ν,hc]

theorem power_reflect (d : ℕ) (a : R.positive) (δ : B.Weight) :
    R.orbitDiff μ ν (B.weightEval (R.dualElement K (R.reflect a δ)) ^ d) =
      R.orbitDiff μ ν (B.weightEval (R.dualElement K δ) ^ d) := by
  have he (ξ : B.Weight) :
      ∑ w : R.weyl, (B.weightEval (R.dualElement K (R.reflect a δ)) ^ d) (w.val ξ) =
      ∑ w : R.weyl, (B.weightEval (R.dualElement K δ) ^ d) (w.val ξ) := by
    refine Fintype.sum_equiv (Equiv.mulLeft (R.reflection a)) _ _ fun w ↦ ?_
    rw [Pi.pow_apply,Pi.pow_apply]
    exact congrArg (· ^ d) (R.dual_reflection K a (w.val ξ) δ).symm
  rw [orbitDiff_apply,orbitDiff_apply,he μ,he ν]

theorem power_invariant (d : ℕ) (w : R.weyl) (δ : B.Weight) :
    R.orbitDiff μ ν (B.weightEval (R.dualElement K (w.val δ)) ^ d) =
      R.orbitDiff μ ν (B.weightEval (R.dualElement K δ) ^ d) := by
  refine StringOperator.preserved_by_generators (fun g : R.weyl ↦ fun x ↦ g.val x)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) _ (R.generated R.root_geometry)
    (fun x ↦ R.orbitDiff μ ν (B.weightEval (R.dualElement K x) ^ d) =
      R.orbitDiff μ ν (B.weightEval (R.dualElement K δ) ^ d)) ?_ ?_ w δ rfl
  · rintro _ ⟨a,rfl⟩ x
    exact (R.reflect a.val).symm_apply_apply x
  rintro _ ⟨a,rfl⟩ x h
  exact (R.power_reflect K μ ν d a.val x).trans h

end Flag.Roots
end BMSZ.Counting.Continuation.AV
