import CombUnipotent.Analysis.SymplecticCompactFrame

/-! # The canonical unitary action on the Schwartz model -/

noncomputable section
namespace BMSZ.Analysis.Symplectic.CompactFrame
open Module Real Heisenberg
open scoped InnerProductSpace

variable {l : ℕ}

def read (l : ℕ) : Phase l ≃L[ℝ] PhaseSpace l := LinearEquiv.toContinuousLinearEquiv {
  toFun := fun x ↦ (fun i ↦ x (i,true),fun i ↦ x (i,false))
  invFun := fun p ↦ join p.1 p.2
  left_inv := by intro x; ext ⟨i,b⟩; cases b <;> rfl
  right_inv := fun _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl }

theorem read_metric (x y : Phase l) :
    Canonical.euclidean (read l x) (read l y) = ⟪x,y⟫_ℝ := by
  change (∑ i, x (i,true) * y (i,true)) + (∑ i, x (i,false) * y (i,false)) = _
  rw [PiLp.inner_apply,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm,add_comm]

theorem read_form (x y : Phase l) :
    alternating (read l x) (read l y) = ⟪turn l x,y⟫_ℝ := by
  rw [← read_metric]
  change alternating (read l x) (read l y) =
    Canonical.euclidean (Canonical.rot (read l x)) (read l y)
  simp only [alternating,Canonical.euclidean,Canonical.rot,dot_comm (read l y).2 (read l x).1,
    show ∀ v w : Coord l, dot (-v) w = -dot v w by intros; simp [dot,Finset.sum_neg_distrib]]
  ring

def reindex (k : K l) : PhaseSpace l ≃L[ℝ] PhaseSpace l :=
  ((read l).symm.trans (U k).toContinuousLinearEquiv).trans (read l)

theorem reindex_read (k : K l) (x : Phase l) : reindex k (read l x) = read l (U k x) := by
  simp [reindex]

def canonical (k : K l) : Canonical l where
  act := (reindex k).toContinuousLinearMap
  form x y := by
    obtain ⟨x,rfl⟩ := (read l).surjective x
    obtain ⟨y,rfl⟩ := (read l).surjective y
    simp only [ContinuousLinearEquiv.coe_coe,reindex_read,read_form,← comm,
      LinearIsometryEquiv.inner_map_map]

theorem canonical_read (k : K l) (x) : (canonical k).act (read l x) = read l (U k x) :=
  reindex_read k x

theorem orthogonal (k : K l) : (canonical k).Orthogonal := by
  intro x y
  obtain ⟨x,rfl⟩ := (read l).surjective x
  obtain ⟨y,rfl⟩ := (read l).surjective y
  rw [canonical_read,canonical_read,read_metric,read_metric,LinearIsometryEquiv.inner_map_map]

def action (l : ℕ) : Canonical.Action (K l) l where
  e := canonical
  one x := by
    obtain ⟨x,rfl⟩ := (read l).surjective x
    rw [canonical_read]; rfl
  mul g h x := by
    obtain ⟨x,rfl⟩ := (read l).surjective x
    rw [canonical_read,canonical_read,canonical_read]; rfl
  cont x := by
    obtain ⟨x,rfl⟩ := (read l).surjective x
    simp only [canonical_read]
    exact (read l).continuous.comp (cont x)
  positive k := by
    obtain ⟨T,h,hv⟩ := (canonical k).fixed (orthogonal k)
    exact ⟨T,h,T.positive_of_fixed hv⟩

theorem action_fixed (k : K l) :
    ((action l).lift k).op (Vacuum.vector l) = Vacuum.vector l :=
  (action l).fixed k ((canonical k).unitary (orthogonal k) ((action l).implements _))

def oscillator (l : ℕ) : Oscillator (K l) l where
  atPoint := (action l).lift
  one := (action l).one_op
  mul g h u := by
    let T := (action l).lift
    have hp : ((T h).trans (T g)).Positive :=
      (T g).pos_left (T h) ((action l).pos g) (action_fixed _)
    exact (T (g*h)).unique_pos _ ((action l).sym_mul _ _) ((action l).pos _) hp u
  strong := (action l).strong

theorem oscillator_point (k : K l) (x : Phase l) (z : ℝ) :
    ((oscillator l).atPoint k).sym (point x z) = point (U k x) z := by
  rw [show (oscillator l).atPoint = (action l).lift from rfl,(action l).sym]
  change Point.mk ((canonical k).act (read l x)).1 ((canonical k).act (read l x)).2 z = _
  rw [canonical_read]; rfl

def rotations (l : ℕ) : Rotations (K l) l where
  rot := (oscillator l).atPoint
  continuous := joint (fun k ↦ ((oscillator l).atPoint k).op.toContinuousLinearMap)
    (oscillator l).strong
  U := U
  comm := comm
  onto := onto
  acts := oscillator_point

end BMSZ.Analysis.Symplectic.CompactFrame
