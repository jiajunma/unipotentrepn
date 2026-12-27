import CombUnipotent.Analysis.QuaternionDoubledRestriction
import CombUnipotent.Analysis.QuaternionFramesSigned

/-! # Compact Cartan frames on the enlarged target -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Doubled
open Heisenberg Real MeasureTheory
open QMat (Column Sp Ostar)

abbrev Signs := Fin 16 → Bool
abbrev Parameter := Compact × Signs

def rot (s : Signs) := Partial.rot fun i ↦ s i = true

def frame (k : Parameter) := (joint (incl k.1)).trans (rot k.2)

theorem frame_unitary (k : Parameter) : (frame k).UnitaryFrame :=
  (compact_frame k.1).trans (Partial.unitary _)

theorem cont_incl : Continuous incl := by unfold incl; fun_prop

theorem frame_continuous :
    Continuous (fun p : Model 16 × Parameter ↦ (frame p.2).op p.1) := by
  have hj : Continuous (fun p : Model 16 × Compact ↦ (joint (incl p.2)).op p.1) :=
    Symplectic.joint (fun k : Compact ↦ (joint (incl k)).op.toContinuousLinearMap)
      (fun u ↦ (osc.strong u).comp cont_incl)
  have hs : Continuous (fun p : Model 16 × Signs ↦ (rot p.2).op p.1) :=
    Symplectic.joint (fun k : Signs ↦ (rot k).op.toContinuousLinearMap)
      (fun _ ↦ continuous_of_discreteTopology)
  have hp : Continuous (fun p : Model 16 × Parameter ↦ ((joint (incl p.2.1)).op p.1,p.2.2)) :=
    (hj.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  simpa only [Function.comp_def,frame,Implementer.trans,ContinuousLinearEquiv.trans_apply] using
    hs.comp hp

def w (p : Pair) := pairWeight (QMat.sp.radial p.2) (QFour.coord p.1)

theorem frame_sym (k : Compact) (s : Signs) (x : Point 16) :
    (frame (k,s)).sym x = (rot s).sym ((joint (incl k)).sym x) := rfl

theorem rectify (u : Coord 16) : ∃ s, ∀ x,
    (rot s).sym (Heisenberg.diagonal u x) =
      Heisenberg.diagonal (fun i ↦ |u i|) ((rot s).sym x) := by
  obtain ⟨s,_,h⟩ := QuaternionFrames.signed_turn u
  exact ⟨s,h⟩

theorem split (p : Pair) :
    ∃ a b, ∀ x, (frame b).sym ((joint p).sym x) =
      Heisenberg.diagonal (fun i ↦ |w p i|) ((frame a).sym x) := by
  obtain ⟨k,j,hp⟩ := decomposition p
  obtain ⟨s,hs⟩ := rectify (w p)
  refine ⟨(j,s),(k⁻¹,s),fun x ↦ ?_⟩
  have he : incl k⁻¹ * p = radial (QFour.coord p.1) (QMat.sp.radial p.2) * incl j := by
    change (incl k)⁻¹ * p = _
    conv_lhs => rhs; rw [hp]
    rw [← mul_assoc,inv_mul_cancel_left]
  rw [frame_sym,frame_sym,← joint_mul,he,joint_mul,radial_sym]
  exact hs ((joint (incl j)).sym x)

def frames : Oscillator.CartanFrames Parameter osc 2 0 0
    (QFour.coord ∘ Prod.fst) (QMat.spCoord.coord ∘ Prod.snd) where
  rot := frame
  continuous := frame_continuous
  unitary := frame_unitary
  frames p := by
    obtain ⟨a,b,⟨sa⟩,⟨sb⟩,⟨d⟩⟩ := matching (QFour.coord p.1) (QMat.spCoord.coord p.2)
    obtain ⟨i,j,h⟩ := split p
    exact ⟨⟨a,b,_,sa,sb,d,i,j,h⟩⟩


end BMSZ.Analysis.Principal.Model.Doubled
