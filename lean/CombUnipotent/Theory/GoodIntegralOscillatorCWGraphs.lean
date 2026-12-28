import CombUnipotent.Theory.GoodIntegralOscillatorCWHowe

/-! # Admissible coordinate targets in a closed relation -/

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

variable {R : ClassicalGroup} {X Y : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {π : R.G →* (X →L[ℂ] X)} {σ : R.G →* (Y →L[ℂ] Y)}

theorem FullAt.relations (h : FullAt R) (hp : ModuleOf R π) (hs : ModuleOf R σ)
    (ha : Rank R π) (hb : Rank R σ) : Relation.ClosedProjections π σ := by
  intro N hc hi
  have hn := ModuleOf.sub (.pair hp hs) N hc (fun g z hz ↦ hi g _ _ hz)
  let a := (ContinuousLinearMap.fst ℂ X Y).comp N.subtypeL
  let b := (ContinuousLinearMap.snd ℂ X Y).comp N.subtypeL
  have ea : Prod.fst '' (N : Set (X × Y)) = Set.range a := by
    ext x
    exact ⟨fun ⟨z,hz,e⟩ ↦ ⟨⟨z,hz⟩,e⟩,fun ⟨z,e⟩ ↦ ⟨z.val,z.prop,e⟩⟩
  have eb : Prod.snd '' (N : Set (X × Y)) = Set.range b := by
    ext y
    exact ⟨fun ⟨z,hz,e⟩ ↦ ⟨⟨z,hz⟩,e⟩,fun ⟨z,e⟩ ↦ ⟨z.val,z.prop,e⟩⟩
  rw [ea,eb]
  exact ⟨h.images hn hp ha a (fun _ _ ↦ rfl),
    h.images hn hs hb b (fun _ _ ↦ rfl)⟩

open SiegelFrobenius SiegelResidual
open Family.SiegelFactors

namespace FullAt

variable {R : ClassicalGroup} (h : FullAt R)
  {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))

include h

theorem projections (hz : Rank R (lowerAction Z)) :
    Relation.ClosedProjections (SiegelResidual.factor P).τ Z.action :=
  h.relations (factor_module P) (lower_module Z) (scalar_rank (chart P) (factor_module P)) hz

theorem data (hz : Rank R (lowerAction Z)) : ClosedData P Z :=
  ⟨h.upper P,h.lower P Z,Relation.images (h.projections P Z hz)⟩

end FullAt
end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
