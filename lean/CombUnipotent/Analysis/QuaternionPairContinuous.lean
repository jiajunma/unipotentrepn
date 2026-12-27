import CombUnipotent.Analysis.QuaternionPairCommutation
import CombUnipotent.Analysis.SymplecticCompact

/-! # The continuous product representation on the Schwartz space -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Heisenberg
open QuaternionAxes (axis axis_surj change switch switch_sym switch_unitary)
open QuaternionFrames (weights)

open Filter Topology

theorem local_joint {l : ℕ} {G : Type*} [TopologicalSpace G] [LocallyCompactSpace G]
    (f : G → Model l →L[ℂ] Model l) (h : ∀ u, Continuous (fun g ↦ f g u)) :
    Continuous (fun p : Model l × G ↦ f p.2 p.1) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨U,hU,hu⟩ := exists_compact_mem_nhds p.2
  have := isCompact_iff_compactSpace.mp hU
  have hj := Symplectic.joint (fun g : U ↦ f g) (fun u ↦ (h u).comp continuous_subtypeVal)
  let V : Set (Model l × G) := Prod.snd ⁻¹' U
  have hv : V ∈ 𝓝 p := continuous_snd.continuousAt.preimage_mem_nhds hu
  have hc : ContinuousOn (fun q : Model l × G ↦ f q.2 q.1) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact hj.comp (show Continuous (fun q : V ↦ (q.val.1,(⟨q.val.2,q.property⟩ : U))) by
      fun_prop)
  exact hc.continuousAt hv

theorem pair_strong (u : Model 8) :
    Continuous (fun p : Sp × Ostar ↦ op p.1 ((rightLift p.2).op u)) := by
  have hj := local_joint (fun g : Sp ↦ (op g).toContinuousLinearMap) (op_strong _)
  have hr : Continuous (fun h : Ostar ↦ (rightLift h).op u) := by
    simp only [right_op]
    exact switch.op.symm.continuous.comp (op_strong _ _)
  change Continuous (fun p : Model 8 × Sp ↦ op p.2 p.1) at hj
  have hp : Continuous (fun p : Sp × Ostar ↦ ((rightLift p.2).op u,p.1)) :=
    (hr.comp continuous_snd).prodMk continuous_fst
  simpa only [Function.comp_def] using hj.comp hp

def pairLift (g : Sp × Ostar) : Implementer 8 := (rightLift g.2).trans (lift g.1)

theorem pairLift_op (g : Sp × Ostar) (u : Model 8) :
    (pairLift g).op u = op g.1 ((rightLift g.2).op u) := rfl

theorem pairLift_sym (g : Sp × Ostar) (x : Point 8) :
    (pairLift g).sym x = sym g.1 ((rightLift g.2).sym x) := rfl

def pairOsc : Oscillator (Sp × Ostar) 8 where
  atPoint := pairLift
  one u := by
    rw [pairLift_op,Prod.snd_one,right_one]
    exact (osc _).one _
  mul g h u := by
    simp only [pairLift_op,Prod.fst_mul,Prod.snd_mul,op_mul,right_mul]
    rw [pair_commute h.1]
  strong := pair_strong

theorem pairLift_mul (g h : Sp × Ostar) (x : Point 8) :
    (pairLift (g*h)).sym x = (pairLift g).sym ((pairLift h).sym x) := by
  simp only [pairLift_sym,Prod.fst_mul,Prod.snd_mul,right_sym,sym_mul]
  rw [← sym_commute h.1 g.2 (change.symm (sym h.2 (change x))),
    MulEquiv.apply_symm_apply]

end BMSZ.Analysis.Principal.Model.QMat
