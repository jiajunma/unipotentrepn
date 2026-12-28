import CombUnipotent.Theory.WavefrontGermKernel

/-! # The subgroup of the ambient group, with the central overlap removed -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

/-- The embedded Levi, so its inclusion is injective even on a cover. -/
abbrev Levi := (embed u).range

def lift (l : Levi u) : LeviCover u := ((embed u).rangeRestrict_surjective l).choose

theorem lift_eq (l : Levi u) : embed u (lift u l) = l.val :=
  congrArg Subtype.val ((embed u).rangeRestrict_surjective l).choose_spec

theorem factor {M : Type} [Monoid M] (f : LeviCover u →* M)
    (h : ∀ x, embed u x = 1 → f x = 1) {x y}
    (he : embed u x = embed u y) : f x = f y := by
  have hz := h (x*y⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel])
  calc
    f x = f (x*y⁻¹*y) := by rw [inv_mul_cancel_right]
    _ = f y := by rw [map_mul,hz,one_mul]

def descendHom {M : Type} [Monoid M] (f : LeviCover u →* M)
    (h : ∀ x, embed u x = 1 → f x = 1) : Levi u →* M where
  toFun l := f (lift u l)
  map_one' := h _ (lift_eq u _)
  map_mul' l r := (factor u f h (x := lift u (l*r)) (y := lift u l * lift u r) (by
    rw [map_mul,lift_eq,lift_eq,lift_eq];rfl)).trans (map_mul f _ _)

theorem descend_apply {M : Type} [Monoid M] (f : LeviCover u →* M)
    (h : ∀ x, embed u x = 1 → f x = 1) (x : LeviCover u) :
    descendHom u f h ((embed u).rangeRestrict x) = f x :=
  factor u f h (lift_eq u _)

theorem factor_parabolic (x : U.G) (hx : x ∈ u.frame.native.par.P) :
    ∃ l : Levi u, ∃ n : u.frame.native.par.N, x = l.val * n.val := by
  obtain ⟨g,r,hr,n,hn,e⟩ := u.frame.native.par.levi x hx
  exact ⟨(embed u).rangeRestrict (g,⟨r,hr⟩),⟨n,hn⟩,e⟩

end BMSZ.Theory.WavefrontRow.Incidence.Germs
