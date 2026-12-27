import CombUnipotent.Analysis.PrincipalWittJointDiagonal
import CombUnipotent.Analysis.QuaternionFramesSigned
import CombUnipotent.Analysis.QuaternionFramesRotation

/-! # Positive Cartan frames for the restricted product action -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three.Split
open Real Heisenberg

abbrev Signs := Fin 24 → Bool
abbrev Parameter := K × Signs

def rot (s : Signs) := Partial.rot fun i ↦ s i = true

def rotor (k : Parameter) := (sourceOsc.atPoint k.1.val).trans (rot k.2)

theorem rotor_unitary (k : Parameter) : (rotor k).UnitaryFrame :=
  (compact_unitary k.1).1.trans (Partial.unitary _)

theorem rotor_continuous :
    Continuous (fun p : Model 24 × Parameter ↦ (rotor p.2).op p.1) := by
  have hj : Continuous (fun p : Model 24 × K ↦ (sourceOsc.atPoint p.2.val).op p.1) :=
    Symplectic.joint (fun k : K ↦ (sourceOsc.atPoint k.val).op.toContinuousLinearMap)
      (fun u ↦ (sourceOsc.strong u).comp continuous_subtypeVal)
  have hs : Continuous (fun p : Model 24 × Signs ↦ (rot p.2).op p.1) :=
    Symplectic.joint (fun k : Signs ↦ (rot k).op.toContinuousLinearMap)
      (fun _ ↦ continuous_of_discreteTopology)
  have hp : Continuous (fun p : Model 24 × Parameter ↦
      ((sourceOsc.atPoint p.2.1.val).op p.1,p.2.2)) :=
    (hj.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  simpa only [Function.comp_def,rotor,Implementer.trans,ContinuousLinearEquiv.trans_apply] using
    hs.comp hp

def frames : Oscillator.CartanFrames Parameter osc 2 0 2
    (coord ∘ Prod.fst) (cartan.coord ∘ Prod.snd) where
  rot := rotor
  continuous := rotor_continuous
  unitary := rotor_unitary
  frames p := by
    obtain ⟨a,b,⟨sa⟩,⟨sb⟩,⟨d⟩⟩ := matching (coord p.1) (cartan.coord p.2)
    obtain ⟨k,l,h⟩ := split_sym (coord p.1) p.2
    obtain ⟨s,_,hs⟩ := QuaternionFrames.signed_turn (weights (coord p.1) (cartan.coord p.2 0))
    refine ⟨⟨a,b,_,sa,sb,d,(l,s),(k,s),fun x ↦ ?_⟩⟩
    change (rot s).sym ((sourceOsc.atPoint k.val).sym ((joint p).sym x)) =
      Heisenberg.diagonal _ ((rot s).sym ((sourceOsc.atPoint l.val).sym x))
    rw [joint_sym,h]
    exact hs _

theorem value (p : Pair) :
    Vacuum.CartanValue 2 0 2 (coord p.1) (cartan.coord p.2) 1 (osc.vacuum p) := by
  obtain ⟨z,hz,h⟩ := frames.value p
  obtain ⟨b,hb,he⟩ := vacuum_positive p
  change Vacuum.CartanValue 2 0 2 (coord p.1) (cartan.coord p.2) z (osc.vacuum p) at h
  have ha := h.abs hz
  rw [he,Complex.norm_real,Real.norm_of_nonneg hb.le] at ha
  have ht := h.eval
  rw [he,← ha] at ht
  have h₁ : z = 1 := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne')
    (ht.symm.trans (one_mul _).symm)
  rwa [h₁] at h

theorem coefficient (p : Pair) :
    osc.vacuum p = (Vacuum.coefficient 2 0 2 (coord p.1) (cartan.coord p.2) : ℂ) := by
  rw [(value p).eval,one_mul]

end BMSZ.Analysis.Principal.Model.Witt.Three.Split
