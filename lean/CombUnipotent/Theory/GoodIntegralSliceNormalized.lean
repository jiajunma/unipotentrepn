import CombUnipotent.Theory.GoodIntegralSliceBundle

/-! # Normalize the two characters in the same Haar convention -/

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

namespace Slice
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H]

/-- In (7.16) inversion applies to the inducing character alone.
Both characters use the same positive square root. -/
def normalizedHom (χ : H →* ℂ) : H →* ℂ where
  toFun := targetScalar χ
  map_one' := by simp [targetScalar]
  map_mul' g h := by
    simp only [targetScalar,map_mul,NNReal.coe_mul,Real.sqrt_mul (NNReal.coe_nonneg _),
      Complex.ofReal_mul]
    ring

def dual (χ : H →* ℂ) : H →* ℂ where
  toFun g := (χ g)⁻¹
  map_one' := by simp
  map_mul' g h := by rw [map_mul,mul_inv]

theorem normalizedDual (χ : H →* ℂ) :
    ⇑(normalizedHom (dual χ)) = targetScalar (fun s ↦ (χ s)⁻¹) := rfl

end Slice

end Directional

end BMSZ.Theory.GoodIntegral
