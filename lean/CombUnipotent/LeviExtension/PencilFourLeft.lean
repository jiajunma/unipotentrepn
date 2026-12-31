import CombUnipotent.LeviExtension.PencilFourZero
import CombUnipotent.LeviExtension.PencilFourPair
import CombUnipotent.LeviExtension.PencilDyadAction
import CombUnipotent.LeviExtension.PencilFourSlope
import CombUnipotent.LeviExtension.PencilFourTail

/-! # The pencil slope acts by one half on u and T u -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (T : End ℂ V) (u v : V)

/-- The pencil slope acts by one half on u and T u. -/
theorem pencil_four_left (T : End ℂ V) (u v : V) (he : Q.ε = -1) (ht : T ∈ Q.p) (hu : T (T u) = 0) (hb : Q.B (T u) u = 0) (ha : Q.B u v = 0) (hp : Q.B (T u) v = 1) : pencilFourSlope Q T u v u = (1 / 2 : ℂ) • u ∧ pencilFourSlope Q T u v (T u) = (1 / 2 : ℂ) • T u := by
  rcases pencil_four_pair (Q := Q) (T := T) (u := u) (v := v) he ht hu hb ha hp with
    ⟨hvu, huTu, hvTu, hTvu, hTvTu⟩
  have huu : Q.B u u = 0 := pencil_four_zero (Q := Q) he u
  have hTuTu : Q.B (T u) (T u) = 0 := pencil_four_zero (Q := Q) he (T u)
  have hd1 : pencilDyad Q u (T v) u = u := by
    simp [pencil_dyad_action, hTvu, huu]
  have hd2 : pencilDyad Q v (T u) u = 0 := by
    simp [pencil_dyad_action, hb, hvu]
  have hd3 : pencilDyad Q u (T v) (T u) = 0 := by
    simp [pencil_dyad_action, hTvTu, huTu]
  have hd4 : pencilDyad Q v (T u) (T u) = -T u := by
    simp [pencil_dyad_action, hTuTu, hvTu]
  have hsub1 :
      (pencilDyad Q u (T v) - pencilDyad Q v (T u)) u = u := by
    simp [LinearMap.sub_apply, hd1, hd2]
  have hsub2 :
      (pencilDyad Q u (T v) - pencilDyad Q v (T u)) (T u) = T u := by
    simp [LinearMap.sub_apply, hd3, hd4]
  constructor
  · rw [pencilFourSlope, LinearMap.smul_apply, hsub1]
  · rw [pencilFourSlope, LinearMap.smul_apply, hsub2]

end BMSZ.Theory.LeviExtension.Effective
