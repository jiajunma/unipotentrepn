import CombUnipotent.Homogeneous.BundleOrder

/-! # The ordered comparison with polynomial descent -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open scoped Classical Fibres

variable {α G ι : Type} [Group G] {U : α → Subgroup G} {r : G → ι → ℂ}
  {C : ∀ i, CoordAlg ℂ (G ⧸ U i)}

variable (q : OrbitFamily U r C)

/-- The integral comparison of the algebraic bundle presentation
with the polynomial descent presentation. -/
def algebraicEquiv : (algebraic U r C).K ≃+o (descent U r).K :=
  (fibreOrder q).trans (orderedEquiv U r).symm

theorem algebraic_triangle (x : (algebraic U r C).K) :
    orderedEquiv U r (algebraicEquiv q x) = fibreOrder q x :=
  (orderedEquiv U r).apply_symm_apply _

theorem algebraic_bundle (E : Bundle U r C) :
    algebraicEquiv q ((algebraic U r C).bundle E) =
      (descent U r).bundle (E.pullback q) := by
  have h : (E.pullback q).fibre = E.fibre q := E.pullback_fibre q
  exact (orderedEquiv U r).injective ((algebraic_triangle q _).trans
    ((fibreOrder_apply q E).trans ((congrArg (Stabilizer.bundles U r).bundle h.symm).trans
      (ordered_bundle U r (E.pullback q)).symm)))

theorem algebraic_restore (D : Datum U r) :
    (algebraicEquiv q).symm ((descent U r).bundle D) =
      (algebraic U r C).bundle (associatedBundle q D.fibre) := by
  have h := (associatedBundle q D.fibre).pullback_fibre q
  exact (algebraicEquiv q).injective (((algebraicEquiv q).apply_symm_apply _).trans
    ((class_of_fibre _ _ (h.trans (associated_fibre q D.fibre))).symm.trans
      (algebraic_bundle q (associatedBundle q D.fibre)).symm))

theorem algebraic_weak (x : (algebraic U r C).K) :
    (descent U r).weak (algebraicEquiv q x) = (algebraic U r C).weak x := by
  rw [← weak,algebraic_triangle,fibreOrder_rank]

theorem algebraic_positive (x : (algebraic U r C).K) :
    algebraicEquiv q x ∈ (descent U r).effective ↔ x ∈ (algebraic U r C).effective := by
  rw [← effective_iff,algebraic_triangle,fibreOrder_positive]

end BMSZ.Homogeneous
