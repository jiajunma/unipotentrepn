import CombUnipotent.Theory.GoodIntegralCompactSeries

/-! # Supply the compact and open-cell values from a single normalized model -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology ContDiff
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  {u : F.Coordinates k} {ψ : u.frame.native.large →* ℂ}
  {L L' : Sections R}

variable (S : ScalarSection u ψ L)

def characterValue (u : F.Coordinates k) (ψ : u.frame.native.large →* ℂ) (t : R.G) : ℂ :=
  if h : t ∈ u.frame.native.large then u.frame.native.char ψ ⟨t,h⟩ else 0

theorem characterValue_on (t : u.frame.native.large) :
    characterValue u ψ t = u.frame.native.char ψ t :=
  dite_eq_left t.prop

/-- The two restrictions in the open-cell comparison both come from
one scalar function on the large group. -/
def scalarValues : Values u.frame.native.large R.native.K.subtype F.ι S.compact
    (fun x h ↦ atGroup S (F.ι h) x) where
  value x g := atGroup S g x
  scalar := characterValue u ψ
  left t ht x g := by
    obtain ⟨p,a,rfl⟩ := u.frame.native.decompose g
    let v : u.frame.native.large := ⟨t,ht⟩
    change atGroup S (v.val * (p.val * _)) x = characterValue u ψ v * atGroup S _ x
    rw [← mul_assoc,← Subgroup.coe_mul,atGroup_apply,atGroup_apply,
      S.formula,S.formula,characterValue_on,map_mul,mul_assoc]
  compact x a := S.translate _ _
  target _ _ := rfl

theorem scalarValues_right (g : R.G) (x : L.X) (t : R.G) :
    (scalarValues S).value (L.τ g x) t = (scalarValues S).value x (t*g) := by
  change atGroup S t (L.τ g x) = atGroup S (t*g) x
  rw [atGroup_apply,atGroup_apply,map_mul]
  rfl

theorem scalarValues_injective : Function.Injective (scalarValues S).value := by
  intro x y h
  apply S.inj
  ext a
  rw [← (scalarValues S).compact,← (scalarValues S).compact,h]

end Directional

end BMSZ.Theory.GoodIntegral
