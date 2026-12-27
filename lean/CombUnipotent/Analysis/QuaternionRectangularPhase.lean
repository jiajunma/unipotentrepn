import CombUnipotent.Analysis.QuaternionRectangularColumns

/-! # The symplectic form and both actions on the real phase space -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Rectangular
open Heisenberg Real Witt
open Witt.Three (datum weyl)
open Witt.Three.Split (V pack pack_dot base base_pack)
open scoped InnerProductSpace

def frame : M ≃L[ℝ] PhaseSpace 24 :=
  pack.prodCongr (pack.trans (base weyl))

theorem frame_eq (x : M) :
    frame x = (pack x.1,pack (datum.J x.2.1,datum.J x.2.2)) :=
  Prod.ext rfl (base_pack weyl _)

theorem frame_metric (x y : M) :
    Canonical.euclidean (frame x) (frame y) = metric x y := by
  simp only [Canonical.euclidean,frame_eq,pack_dot,datum.iso,metric]

theorem frame_form (x y : M) :
    alternating (frame x) (frame y) = metric x (swap (onCols datum.J y)) := by
  rw [alternating,frame_eq,frame_eq,dot_comm]
  simp only [pack_dot,datum.skew_J,metric,onCols,swap]
  ring

def linear (g : SpFour.G) := (frame.symm.trans (move g)).trans frame

theorem linear_frame (g : SpFour.G) (x : M) : linear g (frame x) = frame (move g x) := by
  simp only [linear,ContinuousLinearEquiv.trans_apply,frame.symm_apply_apply]

def motion (g : SpFour.G) : Canonical 24 where
  act := (linear g).toContinuousLinearMap
  form x y := by
    obtain ⟨x,rfl⟩ := frame.surjective x
    obtain ⟨y,rfl⟩ := frame.surjective y
    simp only [ContinuousLinearEquiv.coe_coe,linear_frame,frame_form,commute_complex,
      move_preserves]

theorem motion_frame (g : SpFour.G) (x : M) :
    (motion g).act (frame x) = frame (move g x) := linear_frame g x

theorem motion_one (x) : (motion 1).act x = x := by
  obtain ⟨x,rfl⟩ := frame.surjective x
  rw [motion_frame,move_one]

theorem motion_mul (g h : SpFour.G) (x) :
    (motion (g*h)).act x = (motion g).act ((motion h).act x) := by
  obtain ⟨x,rfl⟩ := frame.surjective x
  rw [motion_frame,move_mul,motion_frame,motion_frame]

theorem motion_cont (x) : Continuous fun g ↦ (motion g).act x := by
  obtain ⟨x,rfl⟩ := frame.surjective x
  simp only [motion_frame]
  exact frame.continuous.comp (move_cont x)

theorem motion_orth (k : SpFour.K) : (motion k.val).Orthogonal := by
  intro x y
  obtain ⟨x,rfl⟩ := frame.surjective x
  obtain ⟨y,rfl⟩ := frame.surjective y
  rw [motion_frame,motion_frame,frame_metric,frame_metric,move_compact]

def point (x : M) (z : ℝ) : Point 24 := ⟨(frame x).1,(frame x).2,z⟩

theorem points (a : Point 24) : ∃ x z, a = point x z :=
  ⟨frame.symm (a.q,a.p),a.z,by simp [point]⟩

theorem motion_point (g : SpFour.G) (x : M) (z : ℝ) :
    (motion g).point (point x z) = point (move g x) z := by
  simp only [Canonical.point,point,Prod.mk.eta,motion_frame]

theorem source_point (k : Three.G) (x : M) (z : ℝ) :
    (Three.Split.sourceOsc.atPoint k).sym (point x z) = point (onCols k x) z := by
  simp only [Three.Split.source_sym,point,frame,ContinuousLinearEquiv.prodCongr_apply,
    ContinuousLinearEquiv.trans_apply]
  rw [← Three.Split.base_mul,inv_mul_cancel_right,Three.Split.base_mul,base_pack k,base_pack k]
  rfl

theorem commuting (k : Three.G) (g : SpFour.G) (a : Point 24) :
    (motion g).point ((Three.Split.sourceOsc.atPoint k).sym a) =
      (Three.Split.sourceOsc.atPoint k).sym ((motion g).point a) := by
  obtain ⟨x,z,rfl⟩ := points a
  rw [source_point,motion_point,motion_point,source_point,commute_source]

end BMSZ.Analysis.Principal.Model.Rectangular
