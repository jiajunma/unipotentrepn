import CombUnipotent.LeviExtension.GeometricTranslation
import CombUnipotent.LeviExtension.RegularOmegaQuotient
import CombUnipotent.LeviExtension.SectionTranslateEquiv
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.CovariantTranslatePoint
import CombUnipotent.LeviExtension.GeometricConjugation
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # A pointwise translate induces the stated linear equivalence of fibre-relation quotients -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment

variable {V G S U Ω : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- A pointwise translate induces the stated linear equivalence of fibre-relation quotients. -/
theorem section_translate_quotient
    (hs : ClassicalCover s) (hl : H ≤ levi s E) (D : H → End ℂ U)
    (φ : Poly (middle Q E) →ₐ[ℂ] S) (c d : S)
    (h : ∀ b : target (wittSymbol hE s φ c) c d, ∀ x ∈ covariantModule hE hl D,
      b.val • x ∈ covariantModule hE hl D)
    (χ : CoverRing.ring s →ₐ[ℂ] Ω) (x : Ω ⊗[ℂ] End ℂ V) (t : Ω) :
    let F := covariantModule hE hl D
    let u := wittSymbol hE s φ c
    let W := Ω ⊗[ℂ] ↥F
    let P₁ := sectionFibreRelations u c d F h (geometricConjugation s χ x) t
    let P₀ := sectionFibreRelations u c d F h x t
    ∃ e : (W ⧸ P₁) ≃ₗ[Ω] (W ⧸ P₀), ∀ z : W,
      e (P₁.mkQ z) = P₀.mkQ (covariantTranslatePoint hE hs hl D χ z) := by
  classical
  let F := covariantModule hE hl D
  let W := Ω ⊗[ℂ] ↥F
  let P1 := sectionFibreRelations (wittSymbol hE s φ c) c d F h
    (geometricConjugation s χ x) t
  let P0 := sectionFibreRelations (wittSymbol hE s φ c) c d F h x t
  change ∃ e : ((W ⧸ P1) ≃ₗ[Ω] (W ⧸ P0)), ∀ z : W,
    e (P1.mkQ z) = P0.mkQ (covariantTranslatePoint hE hs hl D χ z)
  obtain ⟨w, hw⟩ := geometric_translation hE hs hl D χ
  have hw_fwd := hw.1
  have hw_inv := hw.2.1
  obtain ⟨r, hr_fwd, hr_inv⟩ := geometric_conjugation_family s χ
  have hinv : geometricConjugationInverse s χ (geometricConjugation s χ x) = x := by
    have hh := r.symm_apply_apply x
    change r.symm.toLinearMap (r.toLinearMap x) = x at hh
    rw [hr_fwd, hr_inv] at hh
    exact hh
  have hsub : P1.map w.toLinearMap ≤ P0 := by
    rw [hw_fwd]
    exact section_translate_forward hE hs hl D φ c d h χ x t
  have hback0 := section_translate_both hE hs hl D φ c d h χ
    (geometricConjugation s χ x) t
  have hback : P0.map w.symm.toLinearMap ≤ P1 := by
    rw [hw_inv]
    simpa only [hinv] using hback0
  have hPQ : P1.map w.toLinearMap = P0 :=
    regular_omega_equality W P1 P0 w hsub hback
  obtain ⟨e, he⟩ := regular_omega_quotient P1 P0 w hPQ
  refine ⟨e, fun z => ?_⟩
  calc
    e (P1.mkQ z) = P0.mkQ (w z) := he z
    _ = P0.mkQ (covariantTranslatePoint hE hs hl D χ z) := by
      have hwz : w z = covariantTranslatePoint hE hs hl D χ z := by
        change w.toLinearMap z = covariantTranslatePoint hE hs hl D χ z
        rw [hw_fwd]
      exact congrArg (fun y => P0.mkQ y) hwz

end BMSZ.Theory.LeviExtension.CompactBase
