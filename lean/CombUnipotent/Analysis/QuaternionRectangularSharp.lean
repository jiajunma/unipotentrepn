import CombUnipotent.Analysis.QuaternionRectangularOscillator
import CombUnipotent.Analysis.PrincipalWittActual

/-! # The endpoint obstruction on the entire rank-two target -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Rectangular
open Heisenberg Real Witt
open Witt.Three (datum weyl)
open Witt.Three.Split (V pack pack_dot base base_pack)
open scoped InnerProductSpace

open Witt.Three (cartan Realization continuousPicture)

def rotor (k : Parameter) : Implementer 24 :=
  (target.atPoint k.1.val).trans (Three.Split.rotor k.2)

theorem rotor_continuous :
    Continuous fun p : Model 24 × Parameter ↦ (rotor p.2).op p.1 := by
  have hj : Continuous fun p : Model 24 × SpFour.K ↦ (target.atPoint p.2.val).op p.1 :=
    Symplectic.joint (fun k : SpFour.K ↦ (target.atPoint k.val).op.toContinuousLinearMap)
      (fun u ↦ (target.strong u).comp continuous_subtypeVal)
  have hp : Continuous (fun p : Model 24 × Parameter ↦
      ((target.atPoint p.2.1.val).op p.1,p.2.2)) :=
    (hj.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)
  simpa only [rotor,Function.comp_def,Implementer.trans,ContinuousLinearEquiv.trans_apply] using
    Three.Split.rotor_continuous.comp hp

def frames : Oscillator.CartanFrames Parameter osc 2 0 2
    (SpFour.coord ∘ Prod.fst) (cartan.coord ∘ Prod.snd) where
  rot := rotor
  continuous := rotor_continuous
  unitary k := (target_K k.1).1.trans (Three.Split.rotor_unitary k.2)
  frames p := by
    obtain ⟨F⟩ := Three.Split.frames.frames (restrict p)
    obtain ⟨k,j,h⟩ := decomposition p
    refine ⟨⟨F.a,F.b,F.w,F.sa,F.sb,F.pair,(j,F.k),(k,F.j),fun a ↦ ?_⟩⟩
    change (Three.Split.rotor F.j).sym ((target.atPoint k.val).sym ((joint p).sym a)) =
      Heisenberg.diagonal F.w ((Three.Split.rotor F.k).sym ((target.atPoint j.val).sym a))
    rw [restrict_sym p h]
    exact F.split _

theorem value (p : Pair) : Vacuum.CartanValue 2 0 2
    (SpFour.coord p.1) (cartan.coord p.2) 1 (osc.vacuum p) := by
  rw [restrict_vacuum]
  exact Three.Split.value (restrict p)

theorem coefficient (p : Pair) :
    osc.vacuum p = (Vacuum.coefficient 2 0 2 (SpFour.coord p.1) (cartan.coord p.2) : ℂ) := by
  rw [(value p).eval,one_mul]

theorem sharp :
    continuousPicture.paper SpFour.coord osc SpFour.xi SpFour.geometry :=
  Three.full_sharp_paper frames value

theorem sharp_on (Z : Realization) :
    Z.paper SpFour.coord osc SpFour.xi SpFour.geometry :=
  Three.flag_paper _ (Three.full_picture frames value Z)

theorem sharp_restriction {E U : Type*}
    [AddCommGroup E] [AddCommGroup U] [Module ℂ E] [Module ℂ U]
    [TopologicalSpace E] [TopologicalSpace U]
    (i : E →L[ℂ] C(Three.K,ℂ)) (j : U →L[ℂ] C(Three.K,ℂ))
    (hi : ∃ x, i x = 1) (hj : ∃ y, j y = 1) :
    Three.PaperAt SpFour.coord osc SpFour.xi SpFour.geometry i j :=
  Three.flag_paper _ (Three.full_exponent frames value i j hi hj)

end BMSZ.Analysis.Principal.Model.Rectangular
