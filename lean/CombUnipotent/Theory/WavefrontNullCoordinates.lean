import CombUnipotent.Theory.WavefrontNullPlane

/-! # Complex and real realizations of the same doubling plane -/

noncomputable section

namespace BMSZ.Theory.WavefrontRow
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Analysis.QuotientDual Analysis.OpenCell.Kernel
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

open Module BMSZ.ClassicalSpace

variable (u : F.Coordinates k)

def realFlag (z : u.split.flag) : u.split.flagReal u.C₂ :=
  ⟨u.C₂.e z,⟨z,rfl⟩⟩

theorem nullMap_coordinate (x : A.V) (z : u.split.flag) :
    u.C₃.e (nullMap u (x,z)) = plane u.frame.native.Y (u.C₀.e x) (realFlag u z) := by
  rw [u.frame.native.decomposition,nullMap_apply]
  change (_,u.C₂.e (u.split.j x + z.val)) =
    (_,u.frame.native.j (u.C₀.e x) + u.frame.native.l (realFlag u z))
  rw [map_add,middle_coordinate]
  rfl

theorem nullMap_onto (x : u.first.Y) (z : u.split.flagReal u.C₂) :
    ∃ w, u.C₃.e (nullMap u w) = plane u.frame.native.Y x z := by
  obtain ⟨y,rfl⟩ := u.C₀.e.surjective x
  obtain ⟨v,hv⟩ := z.prop
  have hz : realFlag u v = z := Subtype.ext hv
  exact ⟨(y,v),hz ▸ nullMap_coordinate u y v⟩

theorem nullMap_stable (t : u.frame.native.large) :
    ∀ x ∈ LinearMap.range (nullMap u),
      (R.native.defining.data.rep t.val).val x ∈ LinearMap.range (nullMap u) := by
  rintro _ ⟨⟨x,z⟩,rfl⟩
  obtain ⟨y,w,h⟩ := (u.frame.native.large_iff _).mp t.prop (u.C₀.e x) (realFlag u z)
  obtain ⟨v,hv⟩ := nullMap_onto u y w
  refine ⟨v,u.C₃.e.injective ?_⟩
  rw [hv,← u.C₃.action,nullMap_coordinate,h]

end BMSZ.Theory.WavefrontRow
