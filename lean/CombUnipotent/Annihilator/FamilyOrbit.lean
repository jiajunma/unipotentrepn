import CombUnipotent.Annihilator.HalfDimension
import CombUnipotent.Annihilator.DoubleVariety
import CombUnipotent.Annihilator.StrictAV

/-!
# The orbit of a highest weight family and its monotonicity

At this stage an orbit is a subset of the actual Lie dual. Its label by
a Weyl group representation still has to be identified.
-/

noncomputable section

namespace BMSZ.Counting.Continuation.AV
open Wall Module RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {Q : R.Lattice}
  {T : Tensors Q} {I : Type} {Y : HighestLabels B I}

namespace Standards
variable (Z : Standards R Y) (P : Products T Y.obj) (c : Central R) (lam : B.Weight)
  [A : BMSZ.LocalAssumptions.RootAndCentre R]
  [C : BMSZ.LocalAssumptions.FiniteCharacters T]
  [H : BMSZ.LocalAssumptions.HighestCharacters Z]
  [N : BMSZ.LocalAssumptions.VermaNumbers Z]
  [Pr : BMSZ.LocalAssumptions.PrimitiveOrbit D]

theorem hasOrbit (u : R.weyl) :
    ∃ O : D.Orbit, Z.support P c lam u = O.variety := by
  obtain ⟨q,hr,hd⟩ := Q.regular lam A.geometry
  rw [support,Z.family_AV P c lam u q hr hd]
  exact Pr.irreducible B.reductive _ _ (Z.primitive c A.centre.2 (lam+q.val) u)

def supportOrbit (u : R.weyl) : D.Orbit := (Z.hasOrbit P c lam u).choose

theorem orbit_spec (u : R.weyl) :
    Z.support P c lam u = (Z.supportOrbit P c lam u).variety :=
  (Z.hasOrbit P c lam u).choose_spec

theorem regular_support (q : Q.Q) (hr : R.RegularWeight (lam+q.val))
    (hd : R.DominantWeight (lam+q.val)) (u : R.weyl) :
    D.pbw.variety (Z.ideal (lam+q.val) u) = (Z.supportOrbit P c lam u).variety :=
  (Z.family_AV P c lam u q hr hd).symm.trans (Z.orbit_spec P c lam u)

theorem singular_support [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
    (q : Q.Q) (hd : R.DominantWeight (lam+q.val)) (u : R.weyl)
    (hu : Disjoint (R.descents lam u) (Q.wall lam q : Set _)) :
    D.pbw.variety (Z.ideal (lam+q.val) u) = (Z.supportOrbit P c lam u).variety :=
  (Z.singular_AV P c lam q hd u hu).symm.trans (Z.orbit_spec P c lam u)

variable [Tw : BMSZ.LocalAssumptions.Twisting Z] [Rm : BMSZ.LocalAssumptions.RootImages R]

include Tw Rm in
theorem orbit_below (u v : R.weyl) (h : Z.below P c lam u v) :
    (Z.supportOrbit P c lam v).variety ⊆ (Z.supportOrbit P c lam u).variety := by
  rw [← Z.orbit_spec,← Z.orbit_spec]
  exact Z.reach_AV P c lam u v h

include Tw Rm in
theorem half_mono (u v : R.weyl) (h : Z.below P c lam u v) :
    (Z.supportOrbit P c lam v).half ≤ (Z.supportOrbit P c lam u).half :=
  Nat.div_le_div_right (LieData.Orbit.mono _ _ (Z.orbit_below P c lam u v h))

variable [Sl : BMSZ.LocalAssumptions.OrbitalSlices R]

include Tw Rm Sl in
theorem orbit_of_half (u v : R.weyl) (h : Z.below P c lam u v)
    (e : (Z.supportOrbit P c lam v).half = (Z.supportOrbit P c lam u).half) :
    Z.supportOrbit P c lam v = Z.supportOrbit P c lam u := by
  apply Sl.separation B.reductive _ _ (Z.orbit_below P c lam u v h)
  exact (Sl.slices _).1.trans ((congrArg (2 * ·) e).trans (Sl.slices _).1.symm)

include Tw Rm Sl in
theorem orbit_equal (u v : R.weyl) (h : v ∈ Z.doubleCell P c lam u) :
    Z.supportOrbit P c lam v = Z.supportOrbit P c lam u :=
  Z.orbit_of_half P c lam u v h.1
    (le_antisymm (Z.half_mono P c lam u v h.1) (Z.half_mono P c lam v u h.2))

include Tw Rm Sl in
theorem strict_half [W : BMSZ.LocalAssumptions.WallNumbers Z Q]
    [Top : BMSZ.LocalAssumptions.VermaTop Z]
    [BG : BMSZ.LocalAssumptions.ProjectiveHigh Z P c]
    (u v : R.weyl) (h : Z.leftSpan P c lam v < Z.leftSpan P c lam u) :
    (Z.supportOrbit P c lam v).half < (Z.supportOrbit P c lam u).half := by
  have he : (Z.supportOrbit P c lam v).variety ⊂ (Z.supportOrbit P c lam u).variety := by
    rw [← Z.orbit_spec,← Z.orbit_spec]
    exact Z.strict_AV P c lam u v h
  have hd : (Z.supportOrbit P c lam v).dimension < (Z.supportOrbit P c lam u).dimension := by
    refine lt_of_le_of_ne (LieData.Orbit.mono _ _ he.1) fun e ↦ he.2 ?_
    rw [Sl.separation B.reductive _ _ he.1 e]
  rw [(Sl.slices _).1,(Sl.slices _).1] at hd
  omega


end Standards
end BMSZ.Counting.Continuation.AV
