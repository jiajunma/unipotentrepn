import CombUnipotent.Symmetric.MarkedScalarLieRepresentation

/-! # The unique complex Lie algebra action on all coefficient differentials -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : SmoothGroup} {D : LieData} {U : Type} [AddCommGroup U] [Module ℂ U]
  (p : LieData.RealMap A D) (hp : Function.Surjective p.map)
  (ρ : Representation ℂ A.G U)

variable [FiniteDimensional ℂ U]

include hp in
theorem complex_coefficient_operator (h : ScalarDifferentials p ρ) :
    ∃ r : D.L →ₗ[ℂ] End ℂ U, DerivedCoefficients ρ (fun X ↦ r (p.map X)) := by
  unfold ScalarDifferentials at h
  choose P hP using h
  choose T hT using coefficient_operator p hp ρ P hP
  have ha (Z W : D.L) : T (Z + W) = T Z + T W := by
    apply operator_dual_eq
    intro v L
    rw [LinearMap.add_apply, map_add, hT, hT, hT, map_add]
  have hs (c : ℂ) (Z : D.L) : T (c • Z) = c • T Z := by
    apply operator_dual_eq
    intro v L
    rw [LinearMap.smul_apply, map_smul, hT, hT, map_smul]
  refine ⟨{ toFun := T, map_add' := ha, map_smul' := hs }, ?_⟩
  intro X v L
  change A.Differential X (fun g ↦ L (ρ g v)) (L (T (p.map X) v))
  rw [hT]
  exact hP v L X

include hp in
theorem complex_derived_action (h : ScalarDifferentials p ρ) :
    ∃! r : D.L →ₗ⁅ℂ⁆ End ℂ U, DerivedCoefficients ρ (fun X ↦ r (p.map X)) := by
  obtain ⟨r, hr⟩ := complex_coefficient_operator p hp ρ h
  let s : D.L →ₗ⁅ℂ⁆ End ℂ U :=
    { toLinearMap := r
      map_lie' := fun {Z W} ↦ surjective_action_bracket p hp ρ r hr Z W }
  exact ⟨s, hr, fun t ht ↦ complex_derived_unique p hp ρ t s ht hr⟩

include hp in
theorem complex_derived_iff :
    ScalarDifferentials p ρ ↔
      ∃ r : D.L →ₗ⁅ℂ⁆ End ℂ U, DerivedCoefficients ρ (fun X ↦ r (p.map X)) := by
  refine ⟨fun h ↦ (complex_derived_action p hp ρ h).exists, ?_⟩
  rintro ⟨r, hr⟩
  exact coefficient_lie_form p ρ r hr

end BMSZ.Counting.Symmetric.Marked.Cartan
