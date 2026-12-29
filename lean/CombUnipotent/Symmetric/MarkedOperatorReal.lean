import CombUnipotent.Symmetric.MarkedOperatorRealParts
import CombUnipotent.Symmetric.MarkedOperatorRealTests

/-! # Real coordinates of the action and its derived operators -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {ι : Type} [Fintype ι] {A : SmoothGroup}

/-- The complex linear forms see both real coordinates of every column. -/
theorem real_operator_expansion (B : Basis ι ℂ V) (L : (V →L[ℂ] V) →L[ℝ] ℝ) :
    ∃ p : ι → Dual ℂ V, ∀ T : V →L[ℂ] V, L T = ∑ i, (p i (T (B i))).re := by
  obtain ⟨F, hF⟩ := real_dual_from_complex L.toLinearMap
  choose P hP using fun i ↦ operator_column_exists (B.coord i).toContinuousLinearMap
  refine ⟨fun i ↦ F.comp (P i), fun T ↦ (hF T).trans ?_⟩
  exact operator_complex_split B P T (operator_column_sum B P hP T) F

/-- Vanishing of real linear coordinates also detects the zero endomorphism
when the underlying vector space is zero. -/
theorem operator_zero_of_real_tests (T : End ℂ V)
    (h : ∀ L : (V →L[ℂ] V) →L[ℝ] ℝ, L (LinearMap.toContinuousLinearMap T) = 0) :
    T = 0 := by
  let t : V →L[ℂ] V := LinearMap.toContinuousLinearMap T
  have hz : t = 0 := (Module.forall_dual_apply_eq_zero_iff ℝ t).mp
    fun p ↦ h (LinearMap.toContinuousLinearMap p)
  exact congrArg ContinuousLinearMap.toLinearMap hz

variable (ρ : Representation ℂ A.G V) (d : A.lie → End ℂ V)

/-- Each real coordinate is smooth with the prescribed derivative. -/
theorem real_operator_derivative (B : Basis ι ℂ V) (hd : DerivedCoefficients ρ d)
    (X : A.lie) (L : (V →L[ℂ] V) →L[ℝ] ℝ) :
    ∃ u : A.Test, (∀ a, u a = L (LinearMap.toContinuousLinearMap (ρ a))) ∧
      X u 1 = L (LinearMap.toContinuousLinearMap (d X)) := by
  obtain ⟨p, hp⟩ := real_operator_expansion B L
  obtain ⟨u, hu, hx⟩ := real_test_finite_sum X Finset.univ
    (fun i a ↦ (p i (ρ a (B i))).re) (fun i ↦ (p i (d X (B i))).re)
    (fun i ↦ coefficient_real_test X (hd X (B i) (p i)))
  exact ⟨u, fun a ↦ (hu a).trans (hp (LinearMap.toContinuousLinearMap (ρ a))).symm,
    hx.trans (hp (LinearMap.toContinuousLinearMap (d X))).symm⟩

/-- Use all representatives of each smooth real coordinate test. -/
theorem real_operator_zero_iff (B : Basis ι ℂ V) (hd : DerivedCoefficients ρ d)
    (X : A.lie) : d X = 0 ↔
      ∀ (L : (V →L[ℂ] V) →L[ℝ] ℝ) (u : A.Test),
        (∀ a, u a = L (LinearMap.toContinuousLinearMap (ρ a))) → X u 1 = 0 := by
  constructor
  · intro hz L u hu
    obtain ⟨v, hv, he⟩ := real_operator_derivative ρ d B hd X L
    rw [real_test_derivative_unique X u v (fun a ↦ (hu a).trans (hv a).symm), he, hz]
    exact map_zero L
  · intro h
    apply operator_zero_of_real_tests
    intro L
    obtain ⟨u, hu, he⟩ := real_operator_derivative ρ d B hd X L
    exact he.symm.trans (h L u hu)

end BMSZ.Counting.Symmetric.Marked.Cartan
