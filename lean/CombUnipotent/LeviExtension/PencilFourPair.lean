import CombUnipotent.LeviExtension.PencilFourSlope
import CombUnipotent.LeviExtension.PencilFourTail

/-! # The five required pairings follow by symmetry and skewness -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- The five required pairings follow by symmetry and skewness. -/
theorem pencil_four_pair (he : Q.ε = -1) (ht : T ∈ Q.p) (hu : T (T u) = 0) (hb : Q.B (T u) u = 0) (ha : Q.B u v = 0) (hp : Q.B (T u) v = 1) : Q.B v u = 0 ∧ Q.B u (T u) = 0 ∧ Q.B v (T u) = -1 ∧ Q.B (T v) u = 1 ∧ Q.B (T v) (T u) = 0 := by
  have Hskew : ∀ x y : V, Q.B (T x) y + Q.B x (T y) = 0 := ht.1
  have H₁ : Q.B v u = 0 := by
    simpa [he, ha] using Q.B_swap u v
  have H₂ : Q.B u (T u) = 0 := by
    simpa [he, hb] using Q.B_swap (T u) u
  have H₃ : Q.B v (T u) = -1 := by
    simpa [he, hp] using Q.B_swap (T u) v
  have H₄ : Q.B (T v) u = 1 := by
    have h := Hskew v u
    rw [H₃] at h
    linear_combination h
  have H₅ : Q.B (T v) (T u) = 0 := by
    simpa [hu] using Hskew v (T u)
  exact ⟨H₁, H₂, H₃, H₄, H₅⟩

end BMSZ.Theory.LeviExtension.Effective
