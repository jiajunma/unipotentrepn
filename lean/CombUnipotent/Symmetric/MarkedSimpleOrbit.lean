import CombUnipotent.Symmetric.MarkedSimpleAction

/-! # Orbit spans and scalar characters for topologically simple actions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.FiniteIrrep
open Module BMSZ.Theory

theorem finite_actionSpan_of_le {G : Type} [Group G] (X : Action G) (x : X.V)
    (S : Submodule ℂ X.V) [FiniteDimensional ℂ S] (h : ∀ g, X.act g x ∈ S) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun g ↦ X.act g x)) := by
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  exact h g

theorem act_inv_commute {G : Type} [Group G] (X : Action G) {g h : G} (c : Commute g h) (x : X.V) :
    X.act g (X.act h⁻¹ x) = X.act h⁻¹ (X.act g x) := by
  have hact := congrArg (fun k => X.act k x) c.inv_right.eq
  simpa only [map_mul, Module.End.mul_apply] using hact

theorem character_continuous {G : Type} [Group G] [IsMulCommutative G] [TopologicalSpace G]
    (X : Action G) [FiniteDimensional ℂ X.V] (hx : X.Simple)
    (hc : ∀ x, Continuous fun g ↦ X.act g x) :
    Continuous (ofSimple X hx).character := by
  let L : X.V →ₗ[ℂ] ℂ := (ofSimple X hx).frame.symm.toLinearMap
  let v : X.V := (ofSimple X hx).frame 1
  exact L.continuous_of_finiteDimensional.comp (hc v)

theorem lineAction_strong {G : Type} [Group G] [TopologicalSpace G] (χ : G →* ℂ)
    (hc : Continuous χ) (x : ℂ) :
    Continuous fun g ↦ (lineAction χ).act g x := by
  change Continuous fun g ↦ χ g * x
  exact hc.mul continuous_const

theorem character_eq_iff {G : Type} [Group G] [IsMulCommutative G] (X Y : Action G)
    [FiniteDimensional ℂ X.V] [FiniteDimensional ℂ Y.V] (hx : X.Simple) (hy : Y.Simple) :
    (ofSimple X hx).character = (ofSimple Y hy).character ↔
  ∃ f : X.V ≃L[ℂ] Y.V, ∀ g v, f (X.act g v) = Y.act g (f v) := by
  exact (class_iff (ofSimple X hx) (ofSimple Y hy)).symm.trans (ofSimple_eq X Y hx hy)

end BMSZ.Counting.Symmetric.Marked.FiniteIrrep
