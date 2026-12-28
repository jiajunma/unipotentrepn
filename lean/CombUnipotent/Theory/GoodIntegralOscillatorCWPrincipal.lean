import CombUnipotent.Theory.GoodIntegralOscillatorCWScalar

/-! # Closed image into the scalar factors from Harish-Chandra fullness -/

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

namespace FullAt

variable {R : ClassicalGroup} (h : FullAt R)
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))

include h

theorem upper : ClosedSum P := by
  have ha : Rank R (seriesAction P) :=
    admissible_sum (π := fun i ↦ ⇑(P.series i).τ)
      (fun i ↦ (ModuleOf.scalar (P.normalized i) (P.natural i) (.inl rfl)).inverse)
      fun i ↦ scalar_rank (P.normalized i) (.scalar (P.normalized i) (P.natural i) (.inl rfl))
  exact h.images (upper_module F) (series_module P) ha

theorem lower (L : Sections R) (hb : Nonempty (Dual P L)) : ClosedLower Z L := by
  obtain ⟨b⟩ := hb
  have hL := dual_module P b
  exact fun r ↦ h.images (.lift (Z.d r) (Z.phase r)) hL (scalar_rank b hL)

theorem coordinate (j : Characters s) (M : Submodule ℂ (SiegelFrobenius.Space P))
    (hm : SiegelResidual.Subrepresentation (act P) M) :
    IsClosed ((M.map (LinearMap.proj j)) : Set (P.series j).X) := by
  let p := (ContinuousLinearMap.proj (φ := fun i ↦ (P.series i).X) (R := ℂ) j).comp M.subtypeL
  have e : ((M.map (LinearMap.proj j)) : Set (P.series j).X) = Set.range p := by
    ext x
    exact ⟨fun ⟨z,hz,e⟩ ↦ ⟨⟨z,hz⟩,e⟩,fun ⟨z,e⟩ ↦ ⟨z.val,z.prop,e⟩⟩
  rw [e]
  have hj := ModuleOf.scalar (P.normalized j) (P.natural j) (.inl rfl)
  exact h.images (.sub (series_module P) M hm.1 hm.2) hj (scalar_rank (P.normalized j) hj)
    p (fun _ _ ↦ rfl)

end FullAt
end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
