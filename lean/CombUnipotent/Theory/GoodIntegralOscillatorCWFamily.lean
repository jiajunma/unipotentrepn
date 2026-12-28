import CombUnipotent.Theory.GoodIntegralOscillatorCWRelations

/-! # The upper and lower oscillator rows and their scalar targets -/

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

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} (P : F.SiegelFactors) (Z : F.Residue (Lower xs))

def upperAction (F : Family A U R s xs q) :=
  Globalization.sumAction fun j ↦ (F.χ j).twist (residual (F.d j).ambient)

def seriesAction := Globalization.sumAction fun j ↦ (P.series j).τ

def lowerAction := Globalization.sumAction fun j ↦ residual (Z.d j).ambient

theorem upper_module (F : Family A U R s xs q) : ModuleOf R (upperAction F) :=
  .indexed fun j ↦ .twist _ (.lift (F.d j) (F.phase j))

theorem series_module : ModuleOf R (seriesAction P) :=
  .indexed fun j ↦ .scalar (P.normalized j) (P.natural j) (.inl rfl)

theorem lower_module : ModuleOf R (lowerAction Z) :=
  .indexed fun j ↦ .lift (Z.d j) (Z.phase j)

theorem factor_module : ModuleOf R (SiegelResidual.factor P).τ :=
  .scalar (chart P) (P.natural _) (.inl rfl)

theorem dual_module {L : Sections R} (b : Dual P L) : ModuleOf R L.τ :=
  .scalar b (P.natural _) (.inr rfl)

end CW
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
