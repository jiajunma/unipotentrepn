import CombUnipotent.Theory.SiegelSplit
import CombUnipotent.Theory.SiegelLengthParameter

/-! # The Siegel plane in the original coordinates and covering group -/

noncomputable section

namespace BMSZ.Theory.SiegelSeed
open Orbit Orbit.Isotropic Module Analysis Analysis.SectionTen.InductionStep

namespace Frame
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} (D : Frame C)

/-- Use the actual L to parametrize the second summand by the first. -/
def coordinates : (D.X × D.X) ≃ₗ[ℂ] V := by
  let f := D.X.subtype.coprod (C.L.comp D.X.subtype)
  have he : finrank ℂ (D.X × D.X) = finrank ℂ V := by
    rw [finrank_prod,← two_mul]
    exact D.isotropic.complement_iff_half.mp D.split
  have ho : Function.Surjective f := by
    intro v
    obtain ⟨x,hx,_,⟨y,hy,rfl⟩,rfl⟩ := D.decompose v
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩),rfl⟩
  exact LinearEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr ho,ho⟩

theorem coordinates_apply (x y : D.X) : D.coordinates (x,y) = x.val + C.L y := rfl

theorem coordinates_J (x y : D.X) :
    C.J (D.coordinates (x,y)) = D.coordinates (D.J x,D.J y) := by
  rw [coordinates_apply,map_add,C.comm]
  rfl

theorem coordinates_L (x y : D.X) :
    C.L (D.coordinates (x,y)) = D.coordinates (C.d • y,x) := by
  rw [coordinates_apply,map_add,C.L_sq,add_comm]
  rfl

theorem coordinates_h (x y z w : D.X) :
    C.h (D.coordinates (x,y)) (D.coordinates (z,w)) = C.h x z + C.h y w :=
  D.isotropic.pair_metric x y z w

theorem coordinates_B (x y z w : D.X) :
    C.B (D.coordinates (x,y)) (D.coordinates (z,w)) = C.B x (C.L w) + C.ε * C.B z (C.L y) := by
  rw [coordinates_apply,coordinates_apply,map_add C.B,LinearMap.add_apply,map_add,map_add,
    C.B_L,D.null x x.prop z z.prop,D.null y y.prop w w.prop,C.B_swap z,zero_add,add_zero]

variable {R : ClassicalGroup} (F : Frame R.space)

/-- The full inverse image of the stabilizer, including the kernel of the cover. -/
def stabilizer : Subgroup R.G where
  carrier := {g | Keeps F.X (rep R g)}
  one_mem' := by
    change Keeps F.X (rep R 1)
    rw [map_one]
    exact fun _ hx ↦ hx
  mul_mem' := by
    intro g h hg hh
    change Keeps F.X (rep R (g * h))
    rw [map_mul]
    exact Keeps.mul hg hh
  inv_mem' := by
    intro g hg
    change Keeps F.X (rep R g⁻¹)
    rw [map_inv]
    exact Keeps.inv hg

def action : F.stabilizer →* Module.End ℂ F.X where
  toFun g := F.block (g := rep R g.val) g.prop
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (rep R 1).val x.val = _
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (rep R (g.val * h.val)).val x.val = _
    rw [map_mul]
    rfl

theorem action_apply (g : F.stabilizer) (x : F.X) :
    (F.action g x).val = (rep R g.val).val x.val := rfl

def plane : SiegelLength.Plane R where
  frame := F
  P := F.stabilizer
  stabilizes _ := Iff.rfl
  det := LinearMap.det.comp F.action
  determinant _ := rfl

theorem plane_det (g : F.stabilizer) :
    F.plane.det g = LinearMap.det (F.action g) := rfl

end Frame

variable {R : ClassicalGroup}

/-- A prescribed maximal X is the very same subspace used to induce, with
the same stabilizer and determinant character on this group. -/
theorem plane_at (X : Submodule ℂ R.V) (h : Maximal (Isotropic R.space) X) :
    (∃ D : SiegelLength.Plane R, D.frame.X = X) ↔ Split R.space := by
  constructor
  · rintro ⟨D,_⟩
    exact split_iff_frame.mpr ⟨D.frame⟩
  · intro hs
    have he := (split_at R.native.matched h).mp hs
    exact ⟨(Frame.mk X h.1.real h.1.null he).plane,rfl⟩

theorem split_iff_plane (R : ClassicalGroup) :
    Split R.space ↔ Nonempty (SiegelLength.Plane R) := by
  rw [split_iff_frame]
  exact ⟨fun ⟨D⟩ ↦ ⟨D.plane⟩,fun ⟨D⟩ ↦ ⟨D.frame⟩⟩

theorem zero_plane (R : ClassicalGroup) (hz : finrank ℂ R.V = 0) :
    ∃ D : SiegelLength.Plane R, D.frame.X = ⊥ ∧ D.frame.Y = ⊥ ∧ D.P = ⊤ := by
  obtain ⟨hm,hc⟩ := Isotropic.zero R.space hz
  obtain ⟨D,hD⟩ := (plane_at (R := R) ⊥ hm).mpr ⟨⊥,hm,hc⟩
  refine ⟨D,hD,by simp [Frame.Y,hD],?_⟩
  exact top_unique fun g _ ↦ (D.stabilizes g).mpr (by simp [Keeps,hD])

/-- Rebuilding the parabolic and its determinant from the subspace
recovers the supplied inducing plane, including its character. -/
theorem recover_plane (D : SiegelLength.Plane R) : D.frame.plane = D := by
  obtain ⟨F,P,hP,d,hd⟩ := D
  have hp : P = F.stabilizer := Subgroup.ext hP
  subst P
  have he : d = LinearMap.det.comp F.action := by
    apply MonoidHom.ext
    intro g
    exact (hd g).symm
  subst d
  rfl

def planeEquiv (R : ClassicalGroup) :
    SiegelLength.Plane R ≃ {X // Maximal (Isotropic R.space) X ∧
      IsCompl X (opposite R.space X)} :=
  (show SiegelLength.Plane R ≃ Frame R.space from
    ⟨SiegelLength.Plane.frame,Frame.plane,recover_plane,fun _ ↦ rfl⟩).trans (frameEquiv R.space)

theorem planeEquiv_X (D : SiegelLength.Plane R) :
    (planeEquiv R D).val = D.frame.X := rfl

end BMSZ.Theory.SiegelSeed
