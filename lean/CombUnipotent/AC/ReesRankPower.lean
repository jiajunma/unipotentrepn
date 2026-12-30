import CombUnipotent.AC.ReesRankMultiple
import CombUnipotent.Analysis.IntegralGoodFibre

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

variable {R : Type} [CommRing R] {J : Type} [Fintype J]
    (M : J → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module R (M j)]
    (I : Ideal R)

/-- The power of a finite product identifies with the product of powers. -/
theorem power_product_equiv (n : ℕ) :
    Nonempty (↥(power (∀ j, M j) I n) ≃ₗ[R] (∀ j, ↥(power (M j) I n))) := by
  classical
  have h : power (∀ j, M j) I n =
      Submodule.pi Set.univ (fun j => power (M j) I n) := by
    simpa only [power, multiple] using (multiple_product M (I ^ n))
  refine ⟨{
    toFun := fun x => fun j => ⟨x.1 j, by
      have hx : x.1 ∈ Submodule.pi Set.univ (fun j => power (M j) I n) := by
        rw [← h]
        exact x.2
      exact Submodule.mem_pi.mp hx j (Set.mem_univ j)⟩
    invFun := fun y => ⟨fun j => (y j).1, by
      rw [h]
      apply Submodule.mem_pi.mpr
      intro j hj
      exact (y j).2⟩
    left_inv := by
      intro x
      apply Subtype.ext
      rfl
    right_inv := by
      intro y
      funext j
      apply Subtype.ext
      rfl
    map_add' := by
      intro x y
      funext j
      apply Subtype.ext
      rfl
    map_smul' := by
      intro c x
      funext j
      apply Subtype.ext
      rfl
  }⟩

end BMSZ.AC.Rees
