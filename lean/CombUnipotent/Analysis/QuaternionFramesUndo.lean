import CombUnipotent.Analysis.QuaternionFrames
import CombUnipotent.Analysis.SymplecticCompact

/-! # Inversion of a unitary Heisenberg frame -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Implementer

variable {l : ℕ} {S : Implementer l}

private theorem central (h : Point l) (hc : ∀ a, h * a = a * h) :
    h.q = 0 ∧ h.p = 0 := by
  have hd (p : Coord l) (he : dot p p = 0) : p = 0 := by
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (f := fun j ↦ p j * p j) (fun _ _ ↦ mul_self_nonneg _)).mp he i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  constructor
  · apply hd
    have e := congrArg Point.z (hc ⟨0,h.q,0⟩)
    simp only [Point.mul_def,dot_zero] at e
    linarith
  · apply hd
    have e := congrArg Point.z (hc ⟨h.p,0,0⟩)
    simp only [Point.mul_def,zero_dot] at e
    linarith

theorem UnitaryFrame.undo (hs : S.UnitaryFrame) : S.undo.UnitaryFrame := by
  intro v
  let a := S.sym (qline v 1)
  obtain ⟨x,y,hx,hy⟩ := hs.rays a.q a.p
  have h := central (qline v 1 * (rayPoint x y 1)⁻¹) (by
    intro z
    apply S.sym.injective
    simp only [map_mul,map_inv,hx]
    change a * (rayPoint a.q a.p 1)⁻¹ * _ = _ * (a * (rayPoint a.q a.p 1)⁻¹)
    simp [Point.mul_def,rayPoint,show ∀ b : Point l, b⁻¹ =
      Point.mk (-b.q) (-b.p) (-b.z) from fun _ ↦ rfl]
    exact add_comm _ _)
  simp [Point.mul_def,qline,rayPoint,show ∀ b : Point l, b⁻¹ =
    Point.mk (-b.q) (-b.p) (-b.z) from fun _ ↦ rfl] at h
  have he : x = v := (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact h.1)).symm
  have hy0 := h.2
  subst x y
  refine ⟨a.q,a.p,fun t ↦ S.sym.symm_apply_eq.mpr ?_,fun t ↦ S.sym.symm_apply_eq.mpr ?_⟩
  · simpa [rayPoint,qline] using (hx t).symm
  · simpa [rayPoint,pline] using (hy t).symm

end BMSZ.Analysis.Heisenberg.Implementer

namespace BMSZ.Analysis.QuaternionFrames
open Heisenberg Principal.Model.QMat
open QuaternionAxes (V axis)

variable (W : Oscillator Pair 8)

/-- Strong continuity suffices for the two compact parameter families. -/
theorem compact_joint :
    Continuous fun p : Model 8 × Compact ↦ (W.atPoint (incl p.2)).op p.1 := by
  exact Symplectic.joint (fun k : Compact ↦ (W.atPoint (incl k)).op.toContinuousLinearMap)
    (fun u ↦ (W.strong u).comp (show Continuous incl by unfold incl; fun_prop))

def strong_frames (turn : Implementer 8)
    (hturn : ∀ (q p : V) (z : ℝ), turn.sym (axis q p z) = axis (q.1,p.2) (p.1,-q.2) z)
    (hu : turn.UnitaryFrame)
    (hmul : ∀ g h x, (W.atPoint (g*h)).sym x = (W.atPoint g).sym ((W.atPoint h).sym x))
    (hk : ∀ k, (W.atPoint (incl k)).UnitaryFrame)
    (ha : ∀ t r, (W.atPoint (radial t r)).sym = diagonal (weights t r)) :
    Oscillator.CartanFrames (Compact × Bool) W 2 0 0
      (spCoord.coord ∘ Prod.fst) (orthCoord.coord ∘ Prod.snd) :=
  frames W turn hturn hu hmul hk (compact_joint W) ha

end BMSZ.Analysis.QuaternionFrames
