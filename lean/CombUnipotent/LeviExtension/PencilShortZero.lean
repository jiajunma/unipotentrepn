import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The three pencil pairings have the stated values -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (x y : V)

/-- The three pencil pairings have the stated values. -/
theorem pencil_short_zero (he : Q.ε = 1) (ho : Q.B x y = 0) (ha : Q.B x x = 1 / 2) (hb : Q.B y y = -(1 / 2)) :
    Q.B (x + y) (x + y) = 0 ∧ Q.B (x - y) (x - y) = 0 ∧ Q.B (x + y) (x - y) = 1 := by
  have h_yx : Q.B y x = 0 := by
    rw [Q.B_swap x y, he, ho]
    simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_add, LinearMap.add_apply, ha, hb, ho, h_yx]
    ring
  · simp only [map_sub, LinearMap.sub_apply, ha, hb, ho, h_yx]
    ring
  · simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, ha, hb, ho, h_yx]
    ring

end BMSZ.Theory.LeviExtension.Effective
