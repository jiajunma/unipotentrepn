import CombUnipotent.Symmetric.MarkedFieldProducts

/-! # Left translation and the derivatives of all matrix coefficients -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff

variable {A : SmoothGroup}
  {U : Type} [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ A.G U) (d : A.lie → End ℂ U)

/-- No additivity, scalar or bracket condition on the assignment is imposed. -/
def DerivedCoefficients : Prop :=
  ∀ (X : A.lie) (v : U) (L : Dual ℂ U),
    A.Differential X (fun g ↦ L (ρ g v)) (L (d X v))

variable (h : DerivedCoefficients ρ d)

include h in
theorem left_coefficient (X : A.lie) (v : U) (L : Dual ℂ U) (u w : A.Test)
    (hu : ∀ g, L (ρ g v) = (u g : ℂ) + Complex.I * w g) (g : A.G) :
    L (ρ g (d X v)) = (X u g : ℂ) + Complex.I * X w g := by
  have he : (fun t ↦ (L.comp (ρ g)) (ρ t v)) =
      (fun t ↦ (u (g * t) : ℂ) + Complex.I * w (g * t)) :=
    funext fun t ↦ (coefficient_left_mul ρ v L g t).trans (hu (g * t))
  have hd := h X v (L.comp (ρ g))
  rw [he] at hd
  exact complex_differential_unique hd (left_test_differential X u w g)

include h in
theorem derived_second (X Y : A.lie) (v : U) (L : Dual ℂ U) (u w : A.Test)
    (hu : ∀ g, L (ρ g v) = (u g : ℂ) + Complex.I * w g) :
    L (d X (d Y v)) = (X (Y u) 1 : ℂ) + Complex.I * X (Y w) 1 :=
  differential_test_value (h X (d Y v) L) (left_coefficient ρ d h Y v L u w hu)

theorem operator_dual_eq {T S : End ℂ U} (he : ∀ v (L : Dual ℂ U), L (T v) = L (S v)) :
    T = S := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  rw [map_sub, he, sub_self]

include h in
theorem derived_add (X Y : A.lie) : d (X + Y) = d X + d Y := by
  apply operator_dual_eq
  intro v L
  obtain ⟨u, w, hu, hx⟩ := h X v L
  have hy := differential_test_value (h Y v L) hu
  have hs := differential_test_value (h (X + Y) v L) hu
  rw [LinearMap.add_apply, map_add, hx, hy, hs, test_derivation_add]

include h in
theorem derived_smul (r : ℝ) (X : A.lie) : d (r • X) = (r : ℂ) • d X := by
  apply operator_dual_eq
  intro v L
  obtain ⟨u, w, hu, hx⟩ := h X v L
  have hs := differential_test_value (h (r • X) v L) hu
  rw [LinearMap.smul_apply, map_smul, smul_eq_mul, hx, hs, test_derivation_smul]

include h in
theorem derived_bracket (X Y : A.lie) : d ⁅X, Y⁆ = d X * d Y - d Y * d X := by
  apply operator_dual_eq
  intro v L
  obtain ⟨u, w, hu, hz⟩ := h ⁅X, Y⁆ v L
  change L (d ⁅X, Y⁆ v) = L (d X (d Y v) - d Y (d X v))
  rw [map_sub, hz, test_derivation_bracket,
    derived_second ρ d h X Y v L u w hu, derived_second ρ d h Y X v L u w hu]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The assignment therefore defines a representation of the real Lie algebra. -/
def derivedLie (h : DerivedCoefficients ρ d) : A.lie →ₗ⁅ℝ⁆ End ℂ U where
  toFun := d
  map_add' := derived_add ρ d h
  map_smul' r X := by
    change d (r • X) = r • d X
    rw [derived_smul ρ d h]
    exact IsScalarTower.algebraMap_smul ℂ r (d X)
  map_lie' := fun {X Y} ↦ derived_bracket ρ d h X Y

end BMSZ.Counting.Symmetric.Marked.Cartan
