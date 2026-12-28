import CombUnipotent.Theory.WavefrontGermOpenProduct

/-! # Uniqueness of the parabolic coordinates -/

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

theorem levi_le : Levi u ≤ u.frame.native.par.P := fun _ hg ↦ (levi_blocks u hg).1

theorem radical_le : u.frame.native.par.N ≤ u.frame.native.par.P := by
  intro x hx
  exact (u.frame.native.W.radical_le hx).1.1

def splitPair (z : LeviRadical u) : u.frame.native.par.P :=
  ⟨pairMap u z,u.frame.native.par.P.mul_mem (levi_le u z.1.prop) (radical_le u z.2.prop)⟩

theorem split_surjective : Function.Surjective (splitPair u) := by
  intro p
  obtain ⟨l,n,he⟩ := factor_parabolic u p.val p.prop
  exact ⟨(l,n),Subtype.ext he.symm⟩

theorem pair_injective : Function.Injective (pairMap u) := by
  rintro ⟨l,n⟩ ⟨r,t⟩ he
  change l.val * n.val = r.val * t.val at he
  have h : r.val⁻¹ * l.val = t.val * n.val⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,← he,mul_inv_cancel_right]
  have hL := (Levi u).mul_mem ((Levi u).inv_mem r.prop) l.prop
  rw [h] at hL
  have e := radical_in_blocks u
    (u.frame.native.par.N.mul_mem t.prop (u.frame.native.par.N.inv_mem n.prop))
    (levi_blocks u hL)
  exact Prod.ext (Subtype.ext (inv_mul_eq_one.mp (h.trans e)).symm)
    (Subtype.ext (mul_inv_eq_one.mp e).symm)

theorem split_injective : Function.Injective (splitPair u) :=
  fun _ _ h ↦ pair_injective u (congrArg Subtype.val h)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
