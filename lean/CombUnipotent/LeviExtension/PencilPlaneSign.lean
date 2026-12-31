import CombUnipotent.LeviExtension.PencilPlaneAction
import CombUnipotent.LeviExtension.PencilPlaneAmbient
import CombUnipotent.LeviExtension.CayleyPathDifference

/-! # The pencil endomorphism belongs to Q.p -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit ClassicalSpace
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    (u v : V)

/-- The pencil endomorphism belongs to Q.p. -/
theorem pencil_plane_sign (he : Q.ε = 1) (hd : Q.d = 1) (hs : Q.S u = v) :
    ((Q.B v).smulRight u - (Q.B u).smulRight v : End ℂ V) ∈ Q.p := by
  have hS : ∀ x y : V, Q.B (Q.S x) y = Q.B x (Q.S y) := by
    intro x y
    simpa [hd] using Q.S_move x y
  have hSv : Q.S v = u := by
    rw [← hs]
    exact Q.S_sq u
  have h5 : ∀ x : V, Q.B v (Q.S x) = Q.B u x := by
    intro x
    have h := hS u (Q.S x)
    rw [hs, Q.S_sq x] at h
    exact h
  have h6 : ∀ x : V, Q.B u (Q.S x) = Q.B v x := by
    intro x
    have h := hS v (Q.S x)
    rw [hSv, Q.S_sq x] at h
    exact h
  refine ⟨pencil_plane_ambient (u := u) (v := v) (he := he), ?_⟩
  intro x
  rw [(pencil_plane_action (u := u) (v := v)) x,
    (pencil_plane_action (u := u) (v := v)) (Q.S x)]
  simp only [map_sub, map_smul, hs, hSv, h5 x, h6 x]
  abel

end BMSZ.Theory.LeviExtension.Effective
