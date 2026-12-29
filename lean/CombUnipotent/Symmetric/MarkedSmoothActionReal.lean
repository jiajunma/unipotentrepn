import CombUnipotent.Symmetric.MarkedSmoothActionPair

/-! # Real Lie actions of smooth representations and their pullbacks -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A B : SmoothGroup} {U : Type} [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ A.G U)

theorem smooth_point_operator [FiniteDimensional ℂ U] (h : SmoothCoefficients ρ)
    (X : A.lie) : ∃ T : End ℂ U, ∀ v (L : Dual ℂ U),
      A.Differential X (fun a ↦ L (ρ a v)) (L (T v)) := by
  have hz (v : U) (L : Dual ℂ U) : ∃ z, A.Differential X (fun a ↦ L (ρ a v)) z :=
    ((smooth_coefficient_iff _).mp (h v L) X).exists
  choose F hF using hz
  obtain ⟨T, hT⟩ := point_operator ρ X F hF
  refine ⟨T, fun v L ↦ ?_⟩
  rw [hT]
  exact hF v L

theorem smooth_derived_action [FiniteDimensional ℂ U] (h : SmoothCoefficients ρ) :
    ∃! d : A.lie →ₗ⁅ℝ⁆ End ℂ U, DerivedCoefficients ρ d := by
  choose T hT using smooth_point_operator ρ h
  exact ⟨derivedLie ρ T hT, hT, fun d hd ↦ real_derived_unique ρ d _ hd hT⟩

theorem smooth_derived_iff [FiniteDimensional ℂ U] :
    SmoothCoefficients ρ ↔ ∃! d : A.lie →ₗ⁅ℝ⁆ End ℂ U, DerivedCoefficients ρ d := by
  refine ⟨smooth_derived_action ρ, fun h ↦ ?_⟩
  obtain ⟨_, hd⟩ := h.exists
  exact derived_smooth ρ hd

theorem derived_pullback (p : SmoothGroup.Map B A) (d : A.lie →ₗ⁅ℝ⁆ End ℂ U)
    (hd : DerivedCoefficients ρ d) :
    DerivedCoefficients (ρ.comp p.hom) (d.comp p.diff) :=
  fun X v L ↦ test_differential_pull p X (hd (p.diff X) v L)

theorem derived_pullback_eq (p : SmoothGroup.Map B A) (d : A.lie →ₗ⁅ℝ⁆ End ℂ U)
    (hd : DerivedCoefficients ρ d) (k : B.lie →ₗ⁅ℝ⁆ End ℂ U)
    (hk : DerivedCoefficients (ρ.comp p.hom) k) :
    k = d.comp p.diff :=
  real_derived_unique _ k _ hk (derived_pullback ρ p d hd)

end BMSZ.Counting.Symmetric.Marked.Cartan
