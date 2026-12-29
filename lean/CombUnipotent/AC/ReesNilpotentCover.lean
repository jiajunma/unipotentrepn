import CombUnipotent.AC.ReesPointCover
import CombUnipotent.AC.ReesPointOrbit
import CombUnipotent.AC.FinitePieces

/-! # Finitely many homogeneous pieces on every bounded nilpotent locus
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.AC.Orbit

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    {Q : ClassicalSpace V} (s : Cover G Q)

/-- The slice points represented by matrices killed by the given power. -/
def nilpotentPoints (Q : ClassicalSpace V) (n : ℕ) : Set (Affine.RingOf Q →ₐ[ℂ] ℂ) :=
  {e | ∃ x : Q.p, x.val ^ n = 0 ∧ Affine.evaluate x = e}

set_option maxHeartbeats 550000 in
theorem nilpotent_cover [FiniteDimensional ℂ V] (n : ℕ) :
    finiteCover (fun g ↦ Affine.action s g) (nilpotentPoints Q n) := by
  let S := {x : Module.End ℂ V | x ∈ Q.p ∧ x ^ n = 0}
  obtain ⟨T,ht,hs,h⟩ := Boundary.finite_pieces Q n S (fun _ hx ↦ hx.1) (fun _ hx ↦ hx.2)
  let t : T → Q.p := fun y ↦ ⟨y.val,(hs y.prop).1⟩
  letI : Finite T := ht
  let f : T → (Affine.RingOf Q →ₐ[ℂ] ℂ) := fun y ↦ Affine.evaluate (t y)
  refine point_covers s (Set.range f) (Set.finite_range f) (nilpotentPoints Q n) ?_
    (fun x _ ↦ point_orbit (Affine.action s) x)
  intro e
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := h x.val ⟨x.prop,hx⟩
    let z : T := ⟨y,hy⟩
    refine ⟨f z,⟨z,rfl⟩,?_⟩
    exact lift_conjugacy s (t z) x he
  rintro ⟨_,⟨y,rfl⟩,g,rfl⟩
  exact point_power s (t y) n (hs y.prop).2 g

end BMSZ.AC.Rees
