import CombUnipotent.Analysis.QuaternionPairVacuum
import CombUnipotent.Analysis.PrincipalWittDual

/-! # A concrete balanced oscillator with no vacuum hypothesis -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.QMat
open Real Heisenberg
open QuaternionAxes (axis axis_surj change switch switch_sym switch_unitary)
open QuaternionFrames (weights)

open QuaternionFrames (Compact incl)

def pairCompact := (K .symplectic).prod (K .orthogonal)

def compactPair (k : Compact) : pairCompact := ⟨incl k,k.1.property,k.2.property⟩

def weylPair : pairCompact := compactPair
  (⟨weyl _,weyl_unitary _⟩,⟨weyl _,weyl_unitary _⟩)

theorem inverted_axis (s : Form) (t : ℝ) :
    weyl s * a s t * (weyl s)⁻¹ = (a s t)⁻¹ := by
  rw [a,commute,mul_inv_cancel_right,Plane.Data.a_inv]

theorem a_continuous (s : Form) : Continuous (a s) :=
  continuous_subtypeVal.comp ((matrices s).plane.cont.comp (continuous_id'.prodMk continuous_const))

def pairBalanced : pairOsc.Balanced where
  U := pairCompact
  L := weylPair
  fixed k := pairLift_fixed (⟨k.val.1,k.property.1⟩,⟨k.val.2,k.property.2⟩)
  radial g := by
    obtain ⟨k,j,hg⟩ := QuaternionFrames.decomposition g
    let b (t : ℝ) := QuaternionFrames.radial (t * sp.radial g.1) (t * orth.radial g.2)
    refine ⟨compactPair k,compactPair j,b,?_,?_,?_,?_⟩
    · simp only [b,one_mul]
      exact hg
    · simp [b,QuaternionFrames.radial,Plane.Data.a_zero]
    · exact Prod.ext (inverted_axis _ _) (inverted_axis _ _)
    · exact ((a_continuous .symplectic).comp (continuous_id'.mul continuous_const)).prodMk
        ((a_continuous .orthogonal).comp (continuous_id'.mul continuous_const))

def pairSpherical : Vacuum.Spherical pairOsc.vacuum := pairBalanced.spherical

end BMSZ.Analysis.Principal.Model.QMat
