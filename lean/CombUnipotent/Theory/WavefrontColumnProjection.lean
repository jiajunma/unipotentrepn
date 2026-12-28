import CombUnipotent.Theory.WavefrontColumnSmooth

/-! # The continuous Levi projection for the actual parabolic -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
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

def part (p : u.frame.native.par.P) : Levi u := ((pairHomeo u).symm p).1

theorem part_split (l : Levi u) (n : u.frame.native.par.N) :
    part u (splitPair u (l,n)) = l :=
  congrArg Prod.fst ((pairHomeo u).symm_apply_apply (l,n))

theorem part_mul (p q : u.frame.native.par.P) :
    part u (p*q) = part u p * part u q := by
  obtain ⟨⟨r,t⟩,rfl⟩ := split_surjective u p
  obtain ⟨⟨l,n⟩,rfl⟩ := split_surjective u q
  have hs := u.frame.native.W.radical_normal
    (levi_le u ((Levi u).inv_mem l.prop)) t.prop
  rw [inv_inv] at hs
  let s : u.frame.native.par.N := ⟨l.val⁻¹ * t.val * l.val,hs⟩
  have e : splitPair u (r,t) * splitPair u (l,n) = splitPair u (r*l,s*n) := by
    apply Subtype.ext
    change r.val * t.val * (l.val * n.val) = r.val * l.val * (l.val⁻¹ * t.val * l.val * n.val)
    group
  rw [e,part_split,part_split,part_split]

def project : u.frame.native.par.P →* Levi u where
  toFun := part u
  map_mul' := part_mul u
  map_one' := by
    have e : (1 : u.frame.native.par.P) = splitPair u (1,1) := Subtype.ext (one_mul _).symm
    exact (congrArg (part u) e).trans (part_split u 1 1)

theorem project_continuous : Continuous (project u) :=
  continuous_fst.comp (pairHomeo u).symm.continuous

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
