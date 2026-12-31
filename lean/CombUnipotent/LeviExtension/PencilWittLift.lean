import CombUnipotent.LeviExtension.PencilWittSkew
import CombUnipotent.LeviExtension.PencilWittSign
import CombUnipotent.Analysis.IntegralMarkOrbitFrame

/-! # Conjugated pointwise maps belong to Q.p -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.OrthogonalFamily BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {l : ℕ} {A : StringFamily Q l} (H : Frame A)
    (Z : ∀ i, End ℂ (A.row i))

/-- Conjugated pointwise maps belong to Q.p. -/
theorem pencil_witt_lift (hb : ∀ i, Z i ∈ (A.family.D i).g)
    (hs : ∀ i x, diag (A.M i).space i.val (Z i x) =
      -Z i (diag (A.M i).space i.val x)) :
    H.e.conj (sumMap Z) ∈ Q.p := by
  let G := sumMap Z
  let P := H.e.conj G
  have hP (w : A.module) : P (H.e w) = H.e (G w) := by
    change H.e (G (H.e.symm (H.e w))) = H.e (G w)
    rw [H.e.symm_apply_apply]
  change P ∈ Q.p
  constructor
  · intro x y
    obtain ⟨u, rfl⟩ := H.e.surjective x
    obtain ⟨v, rfl⟩ := H.e.surjective y
    rw [hP u, hP v, H.form (G u) v, H.form u (G v)]
    simpa [G] using (pencil_witt_skew (A := A) (Z := Z) hb u v)
  · intro x
    obtain ⟨u, rfl⟩ := H.e.surjective x
    have hvec : grading A (G u) = -(G (grading A u)) := by
      funext i
      change diag (A.M i).space i.val (Z i (u i)) =
        -(Z i (diag (A.M i).space i.val (u i)))
      exact hs i (u i)
    calc
      Q.S (P (H.e u)) = H.e (grading A (G u)) := by
        rw [hP u, H.grade (G u)]
      _ = H.e (-(G (grading A u))) := by rw [hvec]
      _ = -H.e (G (grading A u)) := map_neg H.e _
      _ = -P (H.e (grading A u)) := by rw [hP (grading A u)]
      _ = -P (Q.S (H.e u)) := by rw [← H.grade u]

end BMSZ.Theory.LeviExtension.Effective
