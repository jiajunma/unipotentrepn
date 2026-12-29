import CombUnipotent.Symmetric.MarkedFieldCoefficient

/-! # Duality and brackets for the coefficient differentials -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff
open BMSZ.Counting.Symmetric.Marked.Cartan
attribute [local instance 100] LieRing.ofAssociativeRing

theorem coefficient_lie_form {A : SmoothGroup} {D : LieData} {U : Type} [AddCommGroup U]
    [Module ℂ U] (p : LieData.RealMap A D) (ρ : Representation ℂ A.G U) (r : D.L →ₗ⁅ℂ⁆ End ℂ U)
    (h : DerivedCoefficients ρ (fun X ↦ r (p.map X))) (v : U) (L : Dual ℂ U) :
    ∃ P : Dual ℂ D.L, ∀ X, A.Differential X (fun g ↦ L (ρ g v)) (P (p.map X)) := by
  let P : Dual ℂ D.L := {
    toFun := fun Z ↦ L (r Z v),
    map_add' := by intros; simp,
    map_smul' := by intros; simp
  }
  exact ⟨P, fun X ↦ h X v L⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
