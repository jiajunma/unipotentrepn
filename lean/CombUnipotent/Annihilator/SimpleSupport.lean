import CombUnipotent.Annihilator.GeneratedOrbits
import CombUnipotent.Annihilator.Generators
import CombUnipotent.Annihilator.RootGeometry

/-! # Preserving support under the full Weyl group
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

theorem support_of_simple {D : LieData} {B : Flag D} (R : B.Roots) (p : B.Weight → Prop)
    (s : ∀ a : R.simples, ∀ μ, p μ → p (R.reflect a.val μ)) :
  ∀ w : R.weyl, ∀ μ, p μ → p (w.val μ) := by
  refine StringOperator.preserved_by_generators (G := R.weyl) (X := B.Weight)
    (fun g μ ↦ g.val μ) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (Set.range (fun a : R.simples ↦ R.reflection a.val))
    (R.generated R.root_geometry) p ?_ ?_
  · rintro _ ⟨a, rfl⟩ μ
    exact (R.reflect a.val).symm_apply_apply μ
  · rintro _ ⟨a, rfl⟩
    exact s a

end BMSZ.Counting.Continuation.AV.Flag.Roots
