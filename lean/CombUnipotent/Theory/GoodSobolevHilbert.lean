import CombUnipotent.Theory.GoodSobolevCompact

/-! # Strong Hilbert derivatives in every chosen compact direction -/

noncomputable section

namespace BMSZ.Theory.GoodSobolev
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Analysis.OpenCell Analysis.OpenCell.Closure Analysis.OpenCell.Compact
open Filter Topology
open scoped InnerProductSpace

variable {A : Stage} {X : Smooth A} {d : ℝ → A.native.K} (hd : Direction d)
  {D : X.E →L[ℂ] X.E} (b : Witness X)

include hd

omit hd in
theorem invariant (t : ℝ) (x y : X.E) :
    ⟪Bar.inclusion b (translated X d t x),Bar.inclusion b (translated X d t y)⟫_ℂ =
      ⟪Bar.inclusion b x,Bar.inclusion b y⟫_ℂ := by
  exact (b.form.space.pair _ _).trans ((b.form.invariant (d t) x y).trans
    (b.form.space.pair x y).symm)

theorem skew_generator (hg : Generator X d D) (x y : X.E) :
    ⟪Bar.inclusion b x,Bar.inclusion b (D y)⟫_ℂ =
      -⟪Bar.inclusion b (D x),Bar.inclusion b y⟫_ℂ := by
  let : UniformSpace X.E := IsTopologicalAddGroup.rightUniformSpace _
  exact skew (Bar.inclusion b) (invariant (d := d) b) (continuous hd) (zero hd) hg x y

theorem hilbert (he : Bar.Exponentials A) (hg : Generator X d D)
    {y z : b.form.space.H}
    (h : ∀ x, ⟪Bar.inclusion b x,z⟫_ℂ = -⟪Bar.inclusion b (D x),y⟫_ℂ) :
    HasDerivAt (fun t ↦ unitary b d t y) z 0 := by
  have hc (v : b.form.space.H) : Continuous fun t ↦ unitary b d t v :=
    ((b.form.bridge X.strong).strong _).comp (ambient hd).cont
  have hh := orbit (Bar.inclusion b) (add hd) (adjoint hd b) (initial hd he hg) h (Bar.dense b) hc 0
  have hz : unitary b d 0 z = z := by
    rw [unitary,hd.zero,Subgroup.coe_one,map_one]; rfl
  rwa [hz] at hh

end BMSZ.Theory.GoodSobolev
