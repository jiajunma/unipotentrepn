import CombUnipotent.LeviExtension.RestrictionTurn
import CombUnipotent.LeviExtension.CompactModelTensor

/-! # The real compact representative functions on a classical cover -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct


open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit
open Analysis Analysis.OpenCell

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {Q : ClassicalSpace V} {s : Cover G Q} [TopologicalSpace s.realCompact]
  [FiniteDimensional ℂ V] [IsTopologicalGroup s.realCompact] (hc : CompactCoordinates s)
  (hs : ClassicalCover s)

theorem right_finite_iff {K : Type} [Group K] (f : K → ℂ) :
    FineExterior.RightFinite f ↔ QuotientDual.FiniteKernel f := by
  let U := Submodule.span ℂ (Set.range fun a : K ↦ fun x ↦ f (x*a))
  constructor
  · rintro ⟨P,hP,h⟩
    have hle : U ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a,rfl⟩
      exact h a
    exact Submodule.finiteDimensional_of_le hle
  · intro h
    exact ⟨U,h,fun k ↦ Submodule.subset_span ⟨k,rfl⟩⟩

def inverseMap : CoverRing.ring s →ₗ[ℂ] compactCoefficients s.realCompact ℂ where
  toFun b := ⟨fun k ↦ b.val k.val⁻¹,compactCoefficients_scalar.mpr
    ⟨(inverse_regular_finite hc hs b).1,(right_finite_iff _).mpr
      (inverse_regular_finite hc hs b).2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem inverseMap_injective : Function.Injective (inverseMap hc hs) := by
  intro x y h
  apply Subtype.ext
  apply regular_dense hs x.property y.property
  intro k
  have he : x.val (k.val⁻¹)⁻¹ = y.val (k.val⁻¹)⁻¹ :=
    congrFun (congrArg Subtype.val h) k⁻¹
  rwa [inv_inv] at he

variable [CompactSpace s.realCompact] [T2Space s.realCompact]
  [SecondCountableTopology s.realCompact]

theorem inverseMap_surjective : Function.Surjective (inverseMap hc hs) := by
  intro f
  obtain ⟨hf,h⟩ := compactCoefficients_scalar.mp f.property
  obtain ⟨b,hb⟩ := inverse_extend hc hs hf ((right_finite_iff _).mp h)
  exact ⟨b,Subtype.ext (funext hb)⟩

/-- Inversion converts algebraic left translation to the right action
on the compact coefficients of the normalized section model. -/
def inverseRestriction : CoverRing.ring s ≃ₗ[ℂ] compactCoefficients s.realCompact ℂ :=
  LinearEquiv.ofBijective (inverseMap hc hs) ⟨inverseMap_injective hc hs,inverseMap_surjective hc hs⟩

theorem inverseRestriction_apply (b : CoverRing.ring s) (k : s.realCompact) :
    (inverseRestriction hc hs b).val k = b.val k.val⁻¹ := rfl

theorem inverseRestriction_translate (k : s.realCompact) (b : CoverRing.ring s)
    (x : s.realCompact) :
    (inverseRestriction hc hs (translateRegular hs k.val b)).val x =
      (inverseRestriction hc hs b).val (x*k) := by
  rw [inverseRestriction_apply,translateRegular_apply,inverseRestriction_apply,
    Subgroup.coe_mul,mul_inv_rev]

end BMSZ.Theory.LeviExtension.CompactBase
