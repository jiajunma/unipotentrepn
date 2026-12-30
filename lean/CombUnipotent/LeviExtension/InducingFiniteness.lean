import CombUnipotent.AC.ReesPlaneRational
import CombUnipotent.AC.LocalAction
import CombUnipotent.LeviExtension.LiftGrading
import CombUnipotent.LeviExtension.LiftCompact

/-! # Local finiteness and homogeneous spanning in the compact coefficient model -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open Columns Module
open BMSZ.AC BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open scoped TensorProduct

variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]

theorem homogeneous_spans {F : ℕ → End ℂ Y}
    (hF : ∀ m n y, F m (F n y) = if m = n then F n y else 0)
    (hs : ∀ y, ∃ n, ∑ k ∈ Finset.range n, F k y = y) :
    Submodule.span ℂ (homogeneous F) = ⊤ := by
  refine top_unique fun y _ ↦ ?_
  obtain ⟨n,hn⟩ := hs y
  rw [← hn]
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ?_
  intro m
  rw [hF]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {s : Cover G Q} [Module Plane Y] [IsScalarTower ℂ Plane Y]
    {E : Type} [AddCommGroup E] [Module ℂ E]

/-- Polynomial matrix coefficients in the ambient tensor product imply
finite dimensionality of each span of translates in the compact model. -/
theorem finite_compact_span (ρ₀ : G →* End Plane Y) (ρ : G →* End ℂ E)
    (j : Y →ₗ[Plane] Plane ⊗[ℂ] E)
    (hj : Function.Injective j)
    (hjv : ∀ g y, j (ρ₀ g y) = (ρ g).lTensor Plane (j y))
    (hr : Rational s ρ) (y : Y) : Module.Finite ℂ (translates ρ₀ y) := by
  have h := Rees.rational_sub (v := fun g ↦ (ρ₀ g).restrictScalars ℂ)
    (Rees.rational_tensor ρ hr) (j.restrictScalars ℂ) hj hjv
  obtain ⟨U,hU,hu⟩ := (Mixed.local_of_rational h y).1
  have hl : translates ρ₀ y ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact hu g
  exact Module.Finite.of_injective (Submodule.inclusion hl) (Submodule.inclusion_injective hl)

end BMSZ.Theory.LeviExtension.CompactLift
