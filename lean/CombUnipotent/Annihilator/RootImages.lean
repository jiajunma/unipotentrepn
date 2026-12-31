import CombUnipotent.Annihilator.RootReflection
import CombUnipotent.Annihilator.BorelSign

/-!
# Images of roots under the generated Weyl group

Use both directions of a word in reflections on the full adjoint
weights. Maximal solvability determines one of the two signs at the end.
-/

namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

/-- Closure of the root system under the Weyl action. -/
def RootImages : Prop :=
  ∀ (w : R.weyl) (α : R.positive), w.val α.val ∈ R.positive ∨ -w.val α.val ∈ R.positive

theorem weyl_hasRoot (w : R.weyl) {β : B.Weight} {x : D.L}
    (h : B.HasRoot β x) : ∃ y : D.L, B.HasRoot (w.val β) y := by
  let p := fun u : B.Weight ≃ₗ[ℂ] B.Weight ↦
    ∀ γ : B.Weight, ∀ z : D.L, B.HasRoot γ z → ∃ t, B.HasRoot (u γ) t
  have base (α : R.positive) : p (R.reflect α) :=
    fun _ _ hγ ↦ R.reflect_hasRoot α hγ
  have one : p 1 := fun _ z hγ ↦ ⟨z, hγ⟩
  have mul (u v : B.Weight ≃ₗ[ℂ] B.Weight) (hu : p u) (hv : p v) : p (u*v) := by
    intro γ z hγ
    obtain ⟨t, ht⟩ := hv _ z hγ
    exact hu _ t ht
  have both : p w.val ∧ p w.val⁻¹ := by
    refine Subgroup.closure_induction (motive := fun u _ ↦ p u ∧ p u⁻¹)
      ?_ ⟨one, by rw [inv_one]; exact one⟩ ?_ ?_ w.prop
    · rintro _ ⟨α, rfl⟩
      exact ⟨base α, base α⟩
    · intro u v _ _ hu hv
      rw [mul_inv_rev]
      exact ⟨mul _ _ hu.1 hv.1, mul _ _ hv.2 hu.2⟩
    · intro u _ hu
      rw [inv_inv]
      exact hu.symm
  exact both.1 β x h

theorem root_images : R.RootImages := by
  intro w α
  obtain ⟨ha, x, _, hx⟩ := (R.complete α.val).mp α.property
  obtain ⟨y, hy⟩ := R.weyl_hasRoot w hx
  have hn : w.val α.val ≠ 0 := fun he ↦ ha (w.val.injective (he.trans (map_zero w.val).symm))
  rw [R.complete, R.complete]
  exact B.positive_or_neg_of_hasRoot hn hy

end BMSZ.Counting.Continuation.AV.Flag.Roots
