import CombUnipotent.Homogeneous.BundleClasses

/-! # The ordered group of bundles and the full stabilizer group -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

variable (q : OrbitFamily U r C)

theorem fibre_induce :
    (restrictBundle q).onK.comp (induceBundle q).onK = LinearMap.id := by
  apply class_ext
  intro A
  rw [comp_apply,Assignment.on_bundle,Assignment.on_bundle]
  exact congrArg (Stabilizer.bundles U r).bundle (associated_fibre q A)

theorem induce_fibre :
    (induceBundle q).onK.comp (restrictBundle q).onK = LinearMap.id := by
  apply class_ext
  intro E
  rw [comp_apply,Assignment.on_bundle,Assignment.on_bundle]
  exact bundle_class_eq q _ _ (associated_fibre q _)

def fibreLinear : (algebraic U r C).K ≃ₗ[ℤ] (Stabilizer.bundles U r).K :=
  LinearEquiv.ofLinearMap (restrictBundle q).onK (induceBundle q).onK
    (fibre_induce q) (induce_fibre q)

def fibreOrder : (algebraic U r C).K ≃+o (Stabilizer.bundles U r).K where
  __ := (fibreLinear q).toAddEquiv
  map_le_map_iff' := by
    intro x y
    refine ⟨fun h ↦ ?_,fun h ↦ (restrictBundle q).monotone h⟩
    have hh := (induceBundle q).monotone (a := (restrictBundle q).onK x)
      (b := (restrictBundle q).onK y) h
    change ((induceBundle q).onK.comp (restrictBundle q).onK) x ≤
      ((induceBundle q).onK.comp (restrictBundle q).onK) y at hh
    rwa [induce_fibre] at hh

theorem fibreOrder_apply (E : Bundle U r C) :
    fibreOrder q ((algebraic U r C).bundle E) = (Stabilizer.bundles U r).bundle (E.fibre q) :=
  (restrictBundle q).on_bundle E

theorem fibreOrder_symm (A : Stabilizer.Entry U r) :
    (fibreOrder q).symm ((Stabilizer.bundles U r).bundle A) =
      (algebraic U r C).bundle (associatedBundle q A) :=
  (induceBundle q).on_bundle A

theorem fibreOrder_rank (x : (algebraic U r C).K) :
    (Stabilizer.bundles U r).weak (fibreOrder q x) = (algebraic U r C).weak x :=
  LinearMap.congr_fun (restrictBundle q).weak x

theorem fibreOrder_positive (x : (algebraic U r C).K) :
    fibreOrder q x ∈ (Stabilizer.bundles U r).effective ↔ x ∈ (algebraic U r C).effective := by
  rw [← Fibres.nonneg,← Fibres.nonneg,← map_zero (fibreOrder q),map_le_map_iff]

end BMSZ.Homogeneous
