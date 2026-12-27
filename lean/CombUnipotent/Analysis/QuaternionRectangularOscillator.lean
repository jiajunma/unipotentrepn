import CombUnipotent.Analysis.QuaternionRectangularAction

/-! # An honest oscillator representation of the full product group -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Rectangular
open Heisenberg Real Witt
open Witt.Three (datum weyl)
open Witt.Three.Split (V pack pack_dot base base_pack)
open scoped InnerProductSpace

open Three.Split (sourceOsc)

theorem eq_sym (k : Three.G) (g : SpFour.G) (a : Point 24) :
    (target.atPoint g).sym ((sourceOsc.atPoint k).sym a) =
      (sourceOsc.atPoint k).sym ((target.atPoint g).sym a) := by
  rw [target_sym,target_sym,commuting]

theorem eq_compact (k : SpFour.K) (g : Three.G) (u : Model 24) :
    (target.atPoint k.val).op ((sourceOsc.atPoint g).op u) =
      (sourceOsc.atPoint g).op ((target.atPoint k.val).op u) := by
  have h : (sourceOsc.atPoint g).Positive := Three.Split.polarized.vacuum_positive g
  exact ((sourceOsc.atPoint g).commute_of_fixed _ (target_K k).2
    (Implementer.value_nonzero _ h) (fun a ↦ (eq_sym g _ a).symm) u).symm

theorem eq_op (k : SpFour.G) (g : Three.G) (u : Model 24) :
    (target.atPoint k).op ((sourceOsc.atPoint g).op u) =
      (sourceOsc.atPoint g).op ((target.atPoint k).op u) := by
  obtain ⟨i,j,e⟩ := SpFour.kak k
  rw [e,target.mul,target.mul,target.mul,target.mul,eq_compact j,
    target_axis,← Three.Split.commute_op,eq_compact i,target_axis]

abbrev Pair := SpFour.G × Three.G
abbrev Parameter := SpFour.K × Three.Split.Parameter

def joint (p : Pair) := (target.atPoint p.1).trans (sourceOsc.atPoint p.2)

theorem joint_op (p : Pair) (u : Model 24) :
    (joint p).op u = (sourceOsc.atPoint p.2).op ((target.atPoint p.1).op u) := rfl

theorem joint_sym (p : Pair) (a : Point 24) :
    (joint p).sym a = (sourceOsc.atPoint p.2).sym ((target.atPoint p.1).sym a) := rfl

theorem strong (u : Model 24) : Continuous (fun p ↦ (joint p).op u) := by
  have hj := QMat.local_joint (fun g : Three.G ↦
    (sourceOsc.atPoint g).op.toContinuousLinearMap) sourceOsc.strong
  exact hj.comp (((target.strong u).comp continuous_fst).prodMk continuous_snd)

def osc : Oscillator Pair 24 where
  atPoint := joint
  one u := by rw [joint_op,Prod.snd_one,Prod.fst_one,target.one,sourceOsc.one]
  mul p q u := by
    simp only [joint_op,Prod.fst_mul,Prod.snd_mul,sourceOsc.mul,target.mul]
    rw [eq_op]
  strong := strong

def restrict (p : Pair) : Three.Split.Pair :=
  (Multiplicative.ofAdd (SpFour.coord p.1),p.2)

theorem decomposition (p : Pair) :
    ∃ k j : SpFour.K, k.val * p.1 = SpFour.a (SpFour.coord p.1) * j.val := by
  obtain ⟨k,j,h⟩ := SpFour.kak p.1
  refine ⟨k⁻¹,j,?_⟩
  rw [Subgroup.coe_inv,inv_mul_eq_iff_eq_mul,← mul_assoc]
  exact h

theorem target_mul (g h : SpFour.G) (x : Point 24) :
    (target.atPoint (g*h)).sym x =
      (target.atPoint g).sym ((target.atPoint h).sym x) := action.sym_mul _ _ _

theorem restrict_sym (p : Pair) {k j : SpFour.K}
    (h : k.val * p.1 = SpFour.a (SpFour.coord p.1) * j.val) (x : Point 24) :
    (target.atPoint k.val).sym ((joint p).sym x) =
      (Three.Split.joint (restrict p)).sym ((target.atPoint j.val).sym x) := by
  rw [joint_sym,eq_sym,← target_mul,h,target_mul,target_sym (SpFour.a _),motion_axis]
  rfl

theorem restrict_vacuum (p : Pair) :
    osc.vacuum p = Three.Split.osc.vacuum (restrict p) := by
  obtain ⟨k,j,h⟩ := decomposition p
  rw [osc.vacuum_eq,Three.Split.osc.vacuum_eq]
  change pairing ((joint p).op _) _ = pairing ((Three.Split.joint _).op _) _
  rw [← (target.atPoint k.val).iso,joint_op,eq_op,← target.mul,h,target.mul,
    (target_K j).2,(target_K k).2,target_axis]
  rfl

end BMSZ.Analysis.Principal.Model.Rectangular
