import CombUnipotent.LeviExtension.PencilDyadGrading
import CombUnipotent.LeviExtension.PencilDyadSkew
import CombUnipotent.LeviExtension.PencilDyadSwap
import CombUnipotent.LeviExtension.PencilFourTail
import CombUnipotent.LeviExtension.PencilFourSlope

/-! # The scaled dyad belongs to the p-grading -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- The scaled dyad belongs to the p-grading. -/
theorem pencil_four_ambient (he : Q.ε = -1) (hd : Q.d = -1) (hs : Q.S u = v) :
    pencilFourTail Q u v ∈ Q.p := by
  have hSv : Q.S v = u := by
    rw [← hs]
    exact Q.S_sq u
  have hDskew : ∀ x : V, Q.S (pencilDyad Q u v x) =
      -pencilDyad Q u v (Q.S x) := by
    intro x
    have hx := pencil_dyad_grading (Q := Q) (0 : End ℂ V) u v hd x
    rw [hs, hSv] at hx
    rw [pencil_dyad_swap (Q := Q) u v] at hx
    exact hx
  have hDg : pencilDyad Q u v ∈ Q.g :=
    pencil_dyad_skew (Q := Q) u v he
  have hDg' : ∀ x y : V, Q.B (pencilDyad Q u v x) y +
      Q.B x (pencilDyad Q u v y) = 0 := hDg
  have hcg : (-(1 / 4) : ℂ) • pencilDyad Q u v ∈ Q.g := by
    intro x y
    calc
      Q.B (((-(1 / 4) : ℂ) • pencilDyad Q u v) x) y +
          Q.B x (((-(1 / 4) : ℂ) • pencilDyad Q u v) y) =
          (-(1 / 4) : ℂ) *
            (Q.B (pencilDyad Q u v x) y +
              Q.B x (pencilDyad Q u v y)) := by
            simp [map_smul, mul_add]
      _ = 0 := by rw [hDg' x y, mul_zero]
  have hcs : ∀ x : V,
      Q.S (((-(1 / 4) : ℂ) • pencilDyad Q u v) x) =
        -((-(1 / 4) : ℂ) • pencilDyad Q u v) (Q.S x) := by
    intro x
    change Q.S ((-(1 / 4) : ℂ) • pencilDyad Q u v x) =
      -((-(1 / 4) : ℂ) • pencilDyad Q u v (Q.S x))
    simp only [map_smul, hDskew x, smul_neg]
  change (-(1 / 4) : ℂ) • pencilDyad Q u v ∈ Q.g ∧
    ∀ x : V, Q.S (((-(1 / 4) : ℂ) • pencilDyad Q u v) x) =
      -(((-(1 / 4) : ℂ) • pencilDyad Q u v) (Q.S x))
  exact ⟨hcg, hcs⟩

end BMSZ.Theory.LeviExtension.Effective
