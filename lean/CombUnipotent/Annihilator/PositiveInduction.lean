import CombUnipotent.Annihilator.GeneratedOrbits
import CombUnipotent.Annihilator.Generators
import CombUnipotent.Annihilator.RootGeometry
import CombUnipotent.Annihilator.PositiveBracket
import CombUnipotent.Annihilator.SimpleSigns

/-! # Induction on positive roots by stability of the missing roots
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- A nonempty collection of positive roots cannot be stable under all
simple reflections, because it would then contain the negative of a member. -/
theorem induct_positive (P : R.positive → Prop) (hs : ∀ a : R.simples, P a.val)
    (step : ∀ (a : R.simples) (b : R.positive) (hne : b ≠ a.val),
      P ⟨R.reflect a.val b.val, R.simple_preserves a b hne⟩ → P b)
    (b : R.positive) : P b := by
  by_contra hb
  let p : B.Weight → Prop := fun x ↦ ∃ c : R.positive, x = c.val ∧ ¬ P c
  have hn : p (R.reflect b b.val) := by
    refine StringOperator.preserved_by_generators (fun g : R.weyl ↦ fun x ↦ g.val x)
      (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) _ (R.generated R.root_geometry)
      p ?_ ?_ (R.reflection b) b.val ⟨b,rfl,hb⟩
    · rintro _ ⟨a,rfl⟩ x
      exact (R.reflect a.val).symm_apply_apply x
    rintro _ ⟨a,rfl⟩ _ ⟨c,rfl,hc⟩
    have hne : c ≠ a.val := fun e ↦ hc (e.symm ▸ hs a)
    exact ⟨⟨_,R.simple_preserves a c hne⟩,rfl,mt (step a c hne) hc⟩
  rw [R.reflect_self] at hn
  obtain ⟨c,e,_⟩ := hn
  exact R.neg_not_positive b (e.symm ▸ c.prop)

end BMSZ.Counting.Continuation.AV.Flag.Roots
