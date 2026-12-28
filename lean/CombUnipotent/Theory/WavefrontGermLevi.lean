import CombUnipotent.Theory.WavefrontGermActions

/-! # The actual commuting blocks of the Levi, including central covers -/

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

/-- The two commuting factors before quotienting by their common
central kernel. The second is the block preserving both null spaces
and acting trivially on the middle summand. -/
abbrev LeviCover := A.G × u.frame.native.W.levi

def embed : LeviCover u →* U.G where
  toFun l := u.frame.embedding l.1 * l.2.val
  map_one' := by simp
  map_mul' l r := by
    have h := u.frame.native.par.commute r.1 l.2.val l.2.prop
    change u.frame.embedding (l.1*r.1) * (l.2.val*r.2.val) = _
    rw [map_mul,mul_assoc,← mul_assoc (u.frame.embedding r.1),h.eq]
    simp only [mul_assoc]

def includeBlock : u.frame.native.W.levi →* u.frame.native.W.small :=
  Subgroup.inclusion u.frame.native.W.levi_small

/-- The linear block acts by the unnormalized inducing character. -/
def linearCharacter (ψ : u.frame.native.large →* ℂ) : u.frame.native.W.levi →* ℂ :=
  (ψ.comp (smallLift u.frame.native.diagonal)).comp (includeBlock u)

def modulus (l : LeviCover u) : ℝ :=
  Measure.modularCharacter (includeBlock u l.2)

end BMSZ.Theory.WavefrontRow.Incidence.Germs
