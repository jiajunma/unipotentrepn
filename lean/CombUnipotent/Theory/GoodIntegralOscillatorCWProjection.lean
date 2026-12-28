import CombUnipotent.Theory.GoodIntegralOscillatorCWTop

/-! # Closed images on an individual normalized principal factor -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open StarExact.IntegralTests
open ClassicalGroup.Family Analysis.OpenCell.Compact Diagonal.Forms

namespace CW

open SiegelFrobenius SiegelResidual
open Family.SiegelFactors

namespace ClosedAt

variable
  {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))

variable (h : ClosedAt R)
include h

theorem coordinate (j : Characters s) (M : Submodule ℂ (SiegelFrobenius.Space P))
    (hm : SiegelResidual.Subrepresentation (act P) M) :
    IsClosed ((M.map (LinearMap.proj j)) : Set (P.series j).X) := by
  let p := (ContinuousLinearMap.proj (φ := fun i ↦ (P.series i).X) (R := ℂ) j).comp M.subtypeL
  have e : ((M.map (LinearMap.proj j)) : Set (P.series j).X) = Set.range p := by
    ext x
    exact ⟨fun ⟨z,hz,e⟩ ↦ ⟨⟨z,hz⟩,e⟩,fun ⟨z,e⟩ ↦ ⟨z.val,z.prop,e⟩⟩
  rw [e]
  exact h (.sub (series_module P) M hm.1 hm.2)
    (.scalar (P.normalized j) (P.natural j) (.inl rfl)) p (fun _ _ ↦ rfl)

end ClosedAt

namespace ClosedRange
variable (h : ClosedRange)
  {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors)

include h in
theorem coordinate (j : Characters s) (M : Submodule ℂ (SiegelFrobenius.Space P))
    (hm : SiegelResidual.Subrepresentation (act P) M) :
    IsClosed ((M.map (LinearMap.proj j)) : Set (P.series j).X) :=
  ClosedAt.coordinate P h j M hm

end ClosedRange
end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
