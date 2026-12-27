import CombUnipotent.Analysis.PrincipalWittColumns
import CombUnipotent.Analysis.QuaternionPairContinuous

/-! # The split torus commutes on the nose with the source -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Witt.Three.Split
open Heisenberg Real

abbrev A := Multiplicative (Coord 2)
abbrev Pair := A × G
def coord (a : A) : Coord 2 := a.toAdd
def torus (t : Coord 2) : Coord 24 := fun i ↦ t (index.symm i).1
def column (r : ℝ) : Coord 24 := fun i ↦ ![r,0,-r] (index.symm i).2.1
def weights (t : Coord 2) (r : ℝ) := torus t + column r

theorem torus_dilate (t : Coord 2) (x : V) :
    dilate (torus t) (pack x) = pack (exp (-t 0) • x.1,exp (-t 1) • x.2) := by
  funext a
  obtain ⟨⟨i,j,k⟩,rfl⟩ := index.surjective a
  simp only [dilate,torus,index.symm_apply_apply,pack_index]
  fin_cases i <;> fin_cases j <;>
    simp [readCol,read]

theorem column_dilate (r : ℝ) (x : Coord 24) : dilate (column r) x = base (axis (-r)) x := by
  obtain ⟨x,rfl⟩ := pack.surjective x
  rw [base_pack,axis_apply,axis_apply]
  funext a
  obtain ⟨⟨i,j,k⟩,rfl⟩ := index.surjective a
  simp only [dilate,column,index.symm_apply_apply,pack_index]
  fin_cases i <;> fin_cases j <;> simp [readCol,read,diagonal]

theorem commute_base (t : Coord 2) (g : G) (x : Coord 24) :
    base g (dilate (torus t) x) = dilate (torus t) (base g x) := by
  obtain ⟨x,rfl⟩ := pack.surjective x
  simp only [torus_dilate,base_pack,datum.smul_apply]

theorem commute_op (t : Coord 2) (g : G) (u : Model 24) :
    (sourceOsc.atPoint g).op (Heisenberg.scale (torus t) u) =
      Heisenberg.scale (torus t) ((sourceOsc.atPoint g).op u) := by
  ext x
  simp only [source_op,scale_apply,commute_base]

def liftA (t : Coord 2) : Implementer 24 where
  op := intertwiner (torus t)
  sym := Heisenberg.diagonal (torus t)
  iso := scale_unitary _
  cov := covariance _

theorem liftA_op (t : Coord 2) (u : Model 24) :
    (liftA t).op u = Heisenberg.scale (torus t) u := rfl

theorem liftA_strong (u : Model 24) : Continuous (fun a : A ↦ (liftA (coord a)).op u) := by
  let L (a : A) := coordEquiv (torus (coord a))
  have h : Continuous coord := continuous_id
  have h₁ (x : Coord 24) : Continuous (fun a ↦ L a x) := by
    change Continuous (fun a ↦ dilate (torus (coord a)) x)
    unfold dilate torus
    fun_prop
  have h₂ (x : Coord 24) : Continuous (fun a ↦ (L a).symm x) := by
    change Continuous (fun a ↦ dilate (-(torus (coord a))) x)
    unfold dilate torus
    fun_prop
  have h₃ : Continuous (fun a ↦ Heisenberg.factor (torus (coord a))) := by
    unfold Heisenberg.factor torus
    fun_prop
  exact h₃.smul (QMat.Pullback.strong_of_pointwise L u h₁ h₂)

def joint (p : Pair) : Implementer 24 :=
  (liftA (coord p.1)).trans (sourceOsc.atPoint p.2)

theorem joint_op (p : Pair) (u : Model 24) :
    (joint p).op u = (sourceOsc.atPoint p.2).op (Heisenberg.scale (torus (coord p.1)) u) := rfl

theorem joint_sym (p : Pair) (x : Point 24) :
    (joint p).sym x = (sourceOsc.atPoint p.2).sym (Heisenberg.diagonal (torus (coord p.1)) x) := rfl

theorem strong (u : Model 24) : Continuous (fun p ↦ (joint p).op u) := by
  have hj := QMat.local_joint (fun g : G ↦ (sourceOsc.atPoint g).op.toContinuousLinearMap)
    sourceOsc.strong
  exact hj.comp (((liftA_strong u).comp continuous_fst).prodMk continuous_snd)

def osc : Oscillator Pair 24 where
  atPoint := joint
  one u := by
    rw [joint_op,Prod.snd_one,sourceOsc.one,Prod.fst_one]
    exact scale_zero u
  mul p q u := by
    have h : torus (coord (p*q).1) = torus (coord p.1) + torus (coord q.1) := rfl
    rw [joint_op,h,scale_add,Prod.snd_mul,sourceOsc.mul,joint_op,joint_op,commute_op _ q.2]
  strong := strong

end BMSZ.Analysis.Principal.Model.Witt.Three.Split
