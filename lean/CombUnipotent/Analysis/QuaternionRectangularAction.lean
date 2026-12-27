import CombUnipotent.Analysis.QuaternionRectangularAnti

/-! # The genuine target action on the twenty-four real variables -/

noncomputable section
namespace BMSZ.Analysis.Principal.Model.Rectangular
open Heisenberg Real Witt
open Witt.Three (datum weyl)
open Witt.Three.Split (V pack pack_dot base base_pack)
open scoped InnerProductSpace

open Three.Split (liftA torus torus_dilate)

def stretch (t : Coord 2) (x : M) : M :=
  ((exp (t 0) • x.1.1,exp (t 1) • x.1.2),
    (exp (-t 0) • x.2.1,exp (-t 1) • x.2.2))

theorem move_axis (t : Coord 2) (x : M) : move (SpFour.a t) x = stretch t x := by
  apply array.injective
  rw [rows_move]
  change rowOp _ (rows x) = rows (stretch t x)
  simp only [rowOp,ContinuousLinearEquiv.prodCongr_apply,SpFour.act_a,rows,row,stretch,
    Prod.smul_fst,Prod.smul_snd,map_smul]

theorem motion_axis (t : Coord 2) (a : Point 24) :
    (motion (SpFour.a t)).point a = Heisenberg.diagonal (torus t) a := by
  obtain ⟨x,z,rfl⟩ := points a
  rw [motion_point,move_axis]
  have h : -torus t = torus (-t) := rfl
  simp only [point,frame_eq,Heisenberg.diagonal,MulEquiv.coe_mk,Equiv.coe_fn_mk,h,
    torus_dilate,Pi.neg_apply,neg_neg,stretch,map_smul]

theorem liftA_positive (t : Coord 2) : (liftA t).Positive := by
  refine ⟨∏ i, RankOne.overlap (torus t i),Finset.prod_pos (fun i _ ↦ ?_),?_⟩
  · rw [RankOne.overlap_eq]; exact exp_pos _
  · simpa only [one_smul,one_mul] using! vacuum_coefficient (torus t) 1

theorem motion_product (g h : SpFour.G) (a) :
    (motion (g*h)).point a = (motion g).point ((motion h).point a) := by
  simp only [Canonical.point,motion_mul,Prod.mk.eta]

theorem positive (g : SpFour.G) :
    ∃ T, (motion g).Implements T ∧ T.Positive := by
  obtain ⟨k,j,e⟩ := SpFour.kak g
  set t := SpFour.coord g
  rw [e]
  apply Canonical.positive_of_factors _ _ _ (motion_orth k) (motion_orth j) _ (liftA_positive t)
  intro a
  rw [motion_product,motion_product,motion_axis]
  rfl

def action : Canonical.Action SpFour.G 24 :=
  ⟨motion,motion_one,motion_mul,motion_cont,positive⟩

def realStructure : action.Reality where
  R := R.lift
  unitary := R.lift_unitary rfl
  commute := reality
  deform g := by
    obtain ⟨k,j,e⟩ := SpFour.kak g
    refine ⟨fun s ↦ k.val * SpFour.a (s • SpFour.coord g) * j.val,
      (continuous_const.mul (SpFour.a_cont.comp
        (continuous_id'.smul continuous_const))).mul continuous_const,?_,?_⟩
    · simp only [one_smul]; exact e.symm
    · simp only [zero_smul,SpFour.a_zero,mul_one]
      exact (motion _).unitary (motion_orth (k*j)) (action.implements _)

def target : Oscillator SpFour.G 24 := Canonical.Action.oscillator realStructure

theorem target_pos (g : SpFour.G) : (target.atPoint g).Positive := action.pos g

theorem target_sym (g : SpFour.G) (a : Point 24) :
    (target.atPoint g).sym a = (motion g).point a := action.sym g a

theorem target_K (k : SpFour.K) : (target.atPoint k.val).UnitaryFrame ∧
    (target.atPoint k.val).op (Vacuum.vector 24) = Vacuum.vector 24 := by
  have h : (target.atPoint k.val).UnitaryFrame :=
    (motion _).unitary (motion_orth k) (target_sym _)
  exact ⟨h,action.fixed _ h⟩

theorem target_axis (t : Coord 2) (u : Model 24) :
    (target.atPoint (SpFour.a t)).op u = Heisenberg.scale (torus t) u :=
  (target.atPoint _).positive_diagonal _ (fun a ↦ (target_sym _ a).trans (motion_axis t a))
    (target_pos _) _

end BMSZ.Analysis.Principal.Model.Rectangular
