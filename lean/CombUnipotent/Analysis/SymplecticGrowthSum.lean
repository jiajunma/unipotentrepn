import CombUnipotent.Analysis.SymplecticGrowthLift

/-! # The same common weight suffices on any finite direct sum -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

namespace RadialGrowth
open scoped NNReal


open StarExact StarExact.IntegralTests Finset
variable {G J : Type*} [Fintype J] {X : J → Type*}
  [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)] [∀ j, TopologicalSpace (X j)]
  {t : ∀ j, G → X j →L[ℂ] X j} {w : G → ℝ}

theorem sum (hw : ∀ g, 1 ≤ w g) (h : ∀ j, Moderate w (t j)) : Moderate w (piAct t) := by
  classical
  intro x p hp
  let f := fun j ↦ ContinuousLinearMap.single ℂ X j
  choose k c hk using fun j ↦ h j (x j) (p.comp (f j).toLinearMap) (hp.comp (f j).continuous)
  let n := univ.sup k
  refine ⟨n,∑ j, |c j|,fun g ↦ ?_⟩
  have h₁ (j) : p (f j (t j g (x j))) ≤ |c j| * w g ^ n := by
    refine (hk j g).trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
      (pow_nonneg (zero_le_one.trans (hw g)) _)).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (hw g) (le_sup (f := k) (mem_univ j))) (abs_nonneg _)
  have ha (s : Finset J) :
      p (∑ j ∈ s, f j (t j g (x j))) ≤ ∑ j ∈ s, |c j| * w g ^ n := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [sum_insert hj,sum_insert hj]
      exact (map_add_le_add p _ _).trans (add_le_add (h₁ j) ih)
  have he : ∑ j, f j (t j g (x j)) = piAct t g x := by
    simp only [f,ContinuousLinearMap.single_apply]
    exact univ_sum_single (fun j ↦ t j g (x j))
  rw [← he,Finset.sum_mul]
  exact ha univ

end RadialGrowth
end BMSZ.Analysis.Symplectic
